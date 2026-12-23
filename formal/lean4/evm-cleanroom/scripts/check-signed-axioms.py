"""Check selected direct Lean axiom reports, not arbitrary matching suffixes."""
import argparse
import re
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BASE = {
    "SecpRecovery": ("refused_bounds", "checked_point", "recover_checked"),
    "SignedTransaction": ("call_entry_source", "refused_entry", "over_limit"),
}
CREATION = ("admit_creation", "creation_entry_fields", "admit_call", "admit_creation_refused")


def expected(creation):
    modules = dict(BASE)
    if creation:
        modules["SignedTransaction"] += CREATION
    return {f"EVMCleanroom.{module}.{name}": module for module, names in modules.items() for name in names}


def check(logs, creation=False):
    required = expected(creation)
    seen = {}
    for module in BASE:
        for line in logs[module].splitlines():
            name_match = re.match(r"^'([^']+)'", line)
            if not name_match or name_match[1] not in required:
                continue
            name = name_match[1]
            if required[name] != module or name in seen:
                raise ValueError(f"misplaced or duplicate report: {name}")
            rest = line[name_match.end():]
            if rest == " does not depend on any axioms":
                axioms = []
            else:
                match = re.fullmatch(r" depends on axioms: \[([\w.]+(?:, [\w.]+)*)\]", rest)
                if not match:
                    raise ValueError(f"malformed axiom report: {name}")
                axioms = match[1].split(", ")
            if not set(axioms) <= ALLOWED or len(set(axioms)) != len(axioms):
                raise ValueError(f"disallowed or repeated axiom: {name}: {axioms}")
            seen[name] = axioms
    if seen.keys() != required.keys():
        raise ValueError(f"missing reports: {sorted(required.keys() - seen.keys())}")
    return seen


def self_test():
    count = 0
    for creation in (False, True):
        req = expected(creation)
        logs = {module: "\n".join(f"'{name}' depends on axioms: [propext]" for name, owner in req.items() if owner == module) for module in BASE}
        assert check(logs, creation).keys() == req.keys()
        for name, module in req.items():
            line = f"'{name}' depends on axioms: [propext]"
            other = next(m for m in BASE if m != module)
            mutations = [
                {module: logs[module].replace(line, "")},
                {module: logs[module].replace(name, "Other." + name.rsplit(".", 1)[1])},
                {module: logs[module] + "\n" + line},
                {module: logs[module].replace(line, ""), other: logs[other] + "\n" + line},
                {module: logs[module].replace(line, f"'{name}' depends on axioms: [sorryAx]")},
                {module: logs[module].replace(line, f"'{name}' depends on axioms: [propext,]")},
                {module: logs[module].replace(line, f"'{name}' depends on axioms: [propext, propext]")},
                {module: logs[module].replace(line, f"'{name}' depends on axioms: []")},
            ]
            for edit in mutations:
                try:
                    check(dict(logs, **edit), creation)
                except ValueError:
                    count += 1
                else:
                    raise AssertionError((name, edit))
            assert check(dict(logs, **{module: logs[module].replace(line, f"'{name}' does not depend on any axioms")}), creation)[name] == []
    print(f"selected axiom evidence self-test: 2 inventories; {count} rejected mutations")


def main():
    if not __debug__:
        raise SystemExit("assertions required")
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--creation", action="store_true")
    args = parser.parse_args()
    self_test()
    logs = {module: (args.directory / f"{module}.log").read_text(encoding="utf-8") for module in BASE}
    reports = check(logs, args.creation)
    print("actual selected axiom reports:", sorted(name.rsplit(".", 1)[1] for name in reports))
    print("actual selected qualified axiom reports:", sorted(reports))


if __name__ == "__main__":
    main()
