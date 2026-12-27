use super::*;

/// A record's position is the length of the unconsumed suffix, including
/// the record. Only the ordered consumer resolves the expression handles.
#[derive(Clone, Copy)]
pub(crate) struct Application {
    pub(crate) remaining: u32,
    pub(crate) width: u32,
    pub(crate) index: u32,
    pub(crate) function: u32,
    pub(crate) argument: u32,
}

fn application(bytes: &[u8]) -> Option<Application> {
    let mut c = Exact::new(bytes);
    c.literal(b"{\"app\":{\"arg\":")?;
    let argument = u32::try_from(c.natural()?).ok()?;
    c.literal(b",\"fn\":")?;
    let function = u32::try_from(c.natural()?).ok()?;
    c.literal(b"},\"ie\":")?;
    let index = u32::try_from(c.natural()?).ok()?;
    c.literal(b"}")?;
    c.end_of_line(bytes.len())?;
    Some(Application {
        remaining: bytes.len() as u32,
        width: (bytes.len() - c.remaining().len()) as u32,
        index,
        function,
        argument,
    })
}

fn prepare(mut bytes: &[u8]) -> Vec<Application> {
    if bytes.len() > u32::MAX as usize {
        return Vec::new();
    }
    let mut apps = Vec::with_capacity(bytes.len() / 48);
    while !bytes.is_empty() {
        if let Some(app) = application(bytes) {
            bytes = &bytes[app.width as usize..];
            apps.push(app);
        } else if let Some(end) = memchr::memchr(b'\n', bytes) {
            bytes = &bytes[end + 1..];
        } else {
            break;
        }
    }
    apps
}

/// Each lane owns at most one block. Draining in issue order also
/// orders malformed records and errors reading the following block.
pub(crate) fn prepared_blocks(
    mut input: impl Source,
    lanes: usize,
    mut consume: impl FnMut(&[u8], &[Application]) -> Result<()>,
) -> Result<()> {
    use std::sync::mpsc;
    let mut spent = Vec::new();
    if lanes == 0 {
        while let Some(block) = input.next(spent).map_err(|msg| Error::Internal(msg.into()))? {
            consume(&block, &[])?;
            spent = block;
        }
        return Ok(());
    }
    std::thread::scope(|scope| {
        let mut workers = Vec::new();
        for _ in 0..lanes {
            let (send, work) = mpsc::channel::<Vec<u8>>();
            let (done, receive) = mpsc::channel();
            std::thread::Builder::new()
                .name("prepare".into())
                .spawn_scoped(scope, move || {
                    for block in work {
                        let apps = prepare(block.strip_suffix(b"\n").unwrap_or(&block));
                        if done.send((block, apps)).is_err() {
                            break;
                        }
                    }
                })
                .map_err(|e| Error::Internal(format!("cannot start preparation: {e}").into()))?;
            workers.push((send, receive));
        }
        let mut next = 0;
        let mut issued = 0;
        let mut drain = |i: usize| {
            let (block, apps) = workers[i]
                .1
                .recv()
                .map_err(|_| Error::Internal("lost preparation worker".into()))?;
            consume(&block, &apps)?;
            Ok::<_, Error>(block)
        };
        let result = loop {
            let block = match input.next(spent) {
                Ok(Some(block)) => block,
                Ok(None) => break Ok(()),
                Err(message) => break Err(Error::Internal(message.into())),
            };
            spent = if issued == lanes {
                drain(next)?
            } else {
                issued += 1;
                Vec::new()
            };
            workers[next]
                .0
                .send(block)
                .map_err(|_| Error::Internal("lost preparation worker".into()))?;
            next = (next + 1) % lanes;
        };
        for i in 0..issued {
            drain((next + lanes - issued + i) % lanes)?;
        }
        result
    })
}
