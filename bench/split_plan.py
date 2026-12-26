"""Which proofs of a module to run in children, from the times a build before recorded: the set that ends the module soonest."""
import collections

FORK = 0.012   # the owner's time for a fork and for taking the result
START = 0.05   # what a child takes besides its proof
CHILD = 1.07   # a child's time for a proof over the owner's


def read(path):
    """Each module's proofs in order with their times, and its whole time."""
    proofs, whole = collections.defaultdict(list), {}
    for line in open(path):
        module, name, seconds = line.rstrip('\n').split('\t')
        if name == '*': whole[module] = float(seconds)
        elif name[0] != '#': proofs[module].append((name, float(seconds)))
    return proofs, whole


def end(proofs, whole, chosen, width):
    """The module's time with the proofs at `chosen` in children, at most `width` at once; the time outside proofs is
    spread evenly over the module."""
    now, step, running, last = 0.0, max(whole - sum(t for _, t in proofs), 0) / (len(proofs) + 1), [], 0.0
    for i, (_, t) in enumerate(proofs):
        now += step
        running = [e for e in running if e > now]
        if i in chosen and len(running) < width:
            now += FORK; running.append(now + START + t * CHILD); last = max(last, running[-1])
        else: now += t
    return max(now + step, last)


def choose(proofs, whole, width):
    chosen, best = set(), whole
    candidates = [i for i, (_, t) in enumerate(proofs) if t > 2 * FORK]
    while True:
        tried = [(end(proofs, whole, chosen | {i}, width), i) for i in candidates if i not in chosen]
        if not tried or min(tried)[0] > best - 0.01: return chosen, best
        best, i = min(tried); chosen.add(i)


def plan(path, width):
    proofs, whole = read(path)
    out = {}; before = after = 0.0
    for m, ps in proofs.items():
        chosen, t = choose(ps, whole.get(m, 0), width)
        before += whole.get(m, 0); after += t
        if chosen: out[m] = [ps[i][0] for i in sorted(chosen)]
    return out, before, after


if __name__ == '__main__':
    import sys
    path = sys.argv[1]; proofs, whole = read(path)
    for width in (1, 2, 3):
        p, before, after = plan(path, width)
        print(f'at most {width}: {sum(map(len, p.values()))} proofs in {len(p)} modules')
        for m in sorted(p, key=lambda m: -whole[m])[:8]:
            all60 = {i for i, (_, t) in enumerate(proofs[m]) if t >= .06}
            print(f'   {m[-50:]:50} {whole[m]:.2f} s: every large proof {end(proofs[m], whole[m], all60, width):.2f}, chosen {choose(proofs[m], whole[m], width)[1]:.2f} ({len(p[m])} of {len(all60)})')
