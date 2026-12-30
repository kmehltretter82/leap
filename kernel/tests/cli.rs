use std::io::Write;
use std::process::{Command, Stdio};

fn checker() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-kernel"));
    cmd.stdin(Stdio::null()).env("KERNEL_THREADS", "1");
    cmd
}

#[test]
fn startup_error_is_not_a_verdict() {
    let result = checker().env("KERNEL_THREADS", "0").output().unwrap();
    assert_eq!(result.status.code(), Some(3));
}

#[test]
fn worker_panic_is_not_a_verdict() {
    // Writing the diagnostic to a closed pipe panics in the commit thread.
    let (reader, stderr) = std::io::pipe().unwrap();
    drop(reader);
    let result = checker().stderr(stderr).status().unwrap();
    assert_eq!(result.code(), Some(3));
}

#[test]
fn standalone_cli_refuses_vlean_sound_and_certificates() {
    let stream = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n\
{\"il\":1,\"succ\":0}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"String\"}}\n\
{\"in\":2,\"str\":{\"pre\":0,\"str\":\"VLean\"}}\n\
{\"in\":3,\"str\":{\"pre\":2,\"str\":\"Accepted\"}}\n\
{\"in\":4,\"str\":{\"pre\":2,\"str\":\"sound\"}}\n\
{\"in\":5,\"str\":{\"pre\":0,\"str\":\"rec\"}}\n\
{\"in\":6,\"str\":{\"pre\":0,\"str\":\"rec_x\"}}\n\
{\"in\":7,\"num\":{\"pre\":0,\"i\":23}}\n\
{\"in\":8,\"str\":{\"pre\":0,\"str\":\"P\"}}\n\
{\"in\":9,\"str\":{\"pre\":0,\"str\":\"certThm\"}}\n\
{\"ie\":0,\"sort\":0}\n\
{\"ie\":1,\"sort\":1}\n\
{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n\
{\"ie\":3,\"const\":{\"name\":8,\"us\":[]}}\n\
{\"ie\":4,\"bvar\":0}\n\
{\"ie\":5,\"bvar\":1}\n\
{\"ie\":6,\"bvar\":2}\n\
{\"ie\":7,\"forallE\":{\"name\":0,\"type\":0,\"body\":0,\"binderInfo\":\"default\"}}\n\
{\"ie\":8,\"forallE\":{\"name\":0,\"type\":2,\"body\":7,\"binderInfo\":\"default\"}}\n\
{\"ie\":9,\"forallE\":{\"name\":0,\"type\":2,\"body\":8,\"binderInfo\":\"default\"}}\n\
{\"ie\":10,\"lam\":{\"name\":0,\"type\":0,\"body\":4,\"binderInfo\":\"default\"}}\n\
{\"ie\":11,\"lam\":{\"name\":0,\"type\":2,\"body\":10,\"binderInfo\":\"default\"}}\n\
{\"ie\":12,\"lam\":{\"name\":0,\"type\":2,\"body\":11,\"binderInfo\":\"default\"}}\n\
{\"ie\":13,\"const\":{\"name\":3,\"us\":[]}}\n\
{\"ie\":14,\"app\":{\"fn\":13,\"arg\":6}}\n\
{\"ie\":15,\"app\":{\"fn\":14,\"arg\":5}}\n\
{\"ie\":16,\"app\":{\"fn\":15,\"arg\":4}}\n\
{\"ie\":17,\"forallE\":{\"name\":0,\"type\":16,\"body\":5,\"binderInfo\":\"default\"}}\n\
{\"ie\":18,\"forallE\":{\"name\":0,\"type\":0,\"body\":17,\"binderInfo\":\"default\"}}\n\
{\"ie\":19,\"forallE\":{\"name\":0,\"type\":2,\"body\":18,\"binderInfo\":\"default\"}}\n\
{\"ie\":20,\"forallE\":{\"name\":0,\"type\":2,\"body\":19,\"binderInfo\":\"default\"}}\n\
{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":1,\"isUnsafe\":false}}\n\
{\"axiom\":{\"name\":8,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n\
{\"def\":{\"name\":5,\"levelParams\":[],\"type\":0,\"value\":3,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[5]}}\n\
{\"def\":{\"name\":6,\"levelParams\":[],\"type\":0,\"value\":3,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[6]}}\n\
{\"def\":{\"name\":7,\"levelParams\":[],\"type\":0,\"value\":3,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[7]}}\n\
{\"opaque\":{\"name\":3,\"levelParams\":[],\"type\":9,\"value\":12,\"isUnsafe\":false,\"all\":[3]}}\n\
{\"axiom\":{\"name\":4,\"levelParams\":[],\"type\":20,\"isUnsafe\":false}}\n";

    let mut child = Command::new(env!("CARGO_BIN_EXE_leap-kernel"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .env("KERNEL_THREADS", "1")
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(stream.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(1), "standalone CLI must refuse VLean.sound; stderr={}", String::from_utf8_lossy(&out.stderr));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("VLean.sound") && stderr.contains("disabled"),
        "expected VLean.sound OFF refusal on stderr, got: {stderr}"
    );
}
