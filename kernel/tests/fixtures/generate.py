"""Generate fixtures once per set of inputs. Publish only complete directories."""
import hashlib
from pathlib import Path
import tempfile

from exporter import PIN, export, invoke

KERNEL = Path(__file__).resolve().parents[2]
CACHE = KERNEL / "target" / "fixtures"


def generate(root: Path):
    import inductive
    import small
    import verification

    # Native authorization checks the equation schemas of every binary operation.
    operations = "add sub mul pow div mod gcd beq ble land lor xor shiftLeft shiftRight"
    tests = root / "tests"
    tests.mkdir()
    (tests / "nat-init.ndjson").write_bytes(
        export("Init", ["Nat." + op for op in operations.split()])
    )
    slices = tests / "slices"
    slices.mkdir()
    discard = KERNEL / "tests/slices/Discard.lean"
    (slices / "discard.ndjson").write_bytes(export(discard, [
        "convert", "testField", "testRegular", "testAbbrev", "testMatch", "testBranch", "testLiteral",
        "stress", "reverseStress", "regularBoth", "regularBack", "converse", "typeArgument", "proofArgument",
    ]))
    (tests / "changed-field.ndjson").write_bytes(export(discard, ["changed", "convert"]))
    (tests / "probe-box.ndjson").write_bytes(export(discard, ["ProbeBox"]))
    (tests / "probe-query.ndjson").write_bytes(export(discard, ["Payable", "first", "second"]))
    source = KERNEL / "tests/fixtures/sources/DiscardRange.lean"
    # Export each sequence separately so the first declaration controls the worker's cache.
    with tempfile.TemporaryDirectory() as work:
        (Path(work) / source.name).write_bytes(source.read_bytes())
        invoke("lean", ["-o", source.stem + ".olean", source.name], work)
        for roots in [
            ["Box"], ["ShortBox"], ["checkDiscard"], ["shortDiscard"], ["shortShift"],
            ["queued"], ["queuedEq"], ["checkBeats"], ["FreshBox"], ["fresh"], ["NestedFresh"],
            ["leftTerm", "rightTerm"],
            ["seedWarm", "warmOnly"], ["seedAnd", "combo2"], ["firstWarm", "queuedEq"],
            ["discardOuter", "risk", "slowA", "shortA", "fastB"],
        ]:
            contents = invoke("leanexport", [source.stem, "--", *roots], work)
            (tests / ("-".join(roots) + ".ndjson")).write_bytes(contents)
    for module, name in (("Trace", "trace_chain"), ("Borrow", "borrow_eq_one_iff"),
                         ("Enumeration", "resolve_max_zero"), ("Probe", "probeAfterMiss"),
                         ("Probe", "probeRepeatedHead"), ("Tail", "tailEq")):
        source = KERNEL / "tests" / "slices" / (module + ".lean")
        (slices / (name + ".ndjson")).write_bytes(export(source, [name]))
    inductive.generate(tests)
    gate = KERNEL / "tests" / "lean-deviations" / "Gate.lean"
    (tests / "opaque-theorem-major.ndjson").write_bytes(export(gate, ["Issue.gateT"]))
    nat_alias = KERNEL / "tests" / "lean-deviations" / "NatAlias.lean"
    (tests / "nat-alias-conversion.ndjson").write_bytes(export(nat_alias, ["t"]))
    nat_big_alias = KERNEL / "tests" / "lean-deviations" / "NatBigAlias.lean"
    (tests / "nat-big-alias-conversion.ndjson").write_bytes(
        export(nat_big_alias, ["t"], env={"LEAN_NAT_MAX_SIZE": "268435456"})
    )
    small.generate(root)
    verification.generate(root)


def cache():
    digest = hashlib.sha256()
    inputs = [PIN, *(KERNEL / "tests").rglob("*.lean"), *(KERNEL / "tests/fixtures").glob("*.py")]
    for path in sorted(inputs):
        digest.update(str(path.relative_to(KERNEL)).encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return CACHE / digest.hexdigest()


def fixtures():
    destination = cache()
    if not destination.exists():
        CACHE.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=CACHE) as tmp:
            root = Path(tmp) / "inputs"
            root.mkdir()
            generate(root)
            try:
                root.rename(destination)
            except OSError:
                if not destination.is_dir():
                    raise
    return destination


if __name__ == "__main__":
    print(fixtures())
