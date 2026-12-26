#!/usr/bin/env python3
"""Build Solution and exercise every public result from outside its import graph."""
import argparse
from pathlib import Path
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "lean"
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
CONFIG = json.loads((PROJECT / "comparator.json").read_text())
MAIN = {"IBWS.theoremA", "IBWS.theoremB", "IBWS.theoremCompact", "IBWS.theoremStrong",
        "IBWS.theoremHP44", "IBWS.theoremTruncation", "IBWS.theoremInterpolation"}
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
NONE = re.compile(r"'([^']+)' does not depend on any axioms")
ANSI = re.compile(r"\x1b\[[0-9;]*m")


def sources():
    imports = {}
    for file in [PROJECT / "Solution.lean", PROJECT / "IBWS.lean",
                 *sorted((PROJECT / "IBWS").glob("*.lean"))]:
        name = ".".join(file.relative_to(PROJECT).with_suffix("").parts)
        text = file.read_text()
        if not text.startswith("module\n"):
            sys.exit(f"{name} lacks a module header")
        imports[name] = re.findall(r"^(?:public )?import ([\w.]+)", text, re.M)
        if any(i == "Challenge" for i in imports[name]):
            sys.exit(f"{name} imports Challenge")
        bad = re.findall(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|unsafe)\b", text)
        if bad:
            sys.exit(f"{name} contains a prohibited proof mechanism {bad}")
    seen, todo = set(), ["Solution"]
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(i for i in imports[name] if i in imports)
    if set(imports) - seen:
        sys.exit(f"Outside Solution dependency graph {sorted(set(imports)-seen)}")
    challenge = (PROJECT / "Challenge.lean").read_text()
    if any(not i.startswith("Mathlib.") for i in
           re.findall(r"^(?:public )?import ([\w.]+)", challenge, re.M)):
        sys.exit("Challenge imports code outside Mathlib")
    if set(CONFIG["permitted_axioms"]) != ALLOW:
        sys.exit("Inconsistent axiom policy")
    print(f"Checked {len(seen)} modules in Solution and an independent Challenge.", flush=True)


def run(logs, label, *cmd):
    print("$", *cmd, flush=True)
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "1")
    child = subprocess.run(cmd, cwd=PROJECT, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (logs / f"{label}.txt").write_text(child.stdout)
    if child.returncode:
        print(child.stdout[-8000:], file=sys.stderr)
        sys.exit(child.returncode)
    text = ANSI.sub("", child.stdout)
    if label == "build" or label == "version":
        print(text.strip().splitlines()[-1], flush=True)
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, default=ROOT / "logs")
    parser.add_argument("--only-a", action="store_true")
    parser.add_argument("--built", action="store_true", help="Use an existing up-to-date build")
    args = parser.parse_args()
    sources()
    logs = args.logs.resolve()
    logs.mkdir(parents=True, exist_ok=True)
    run(logs, "version", "lake", "env", "lean", "--version")
    if args.built:
        run(logs, "build", "lake", "--no-build", "build")
    else:
        run(logs, "build", "lake", "build")
    files = sorted((PROJECT / "acceptance").glob("Accept*.lean"))
    if args.only_a:
        files = [PROJECT / "acceptance" / "AcceptA.lean"]
    checked = {}
    for file in files:
        text = file.read_text()
        if "import Solution" not in text or "example " not in text:
            sys.exit(f"Independent application missing in {file.name}")
        result = run(logs, file.stem, "lake", "env", "lean", str(file.relative_to(PROJECT)))
        expected = set(re.findall(r"^#print axioms ([\w.]+)", text, re.M))
        parsed = {key: sorted({i.strip() for i in names.split(",") if i.strip()})
                  for key, names in AXIOMS.findall(result)}
        parsed.update({key: [] for key in NONE.findall(result)})
        if not expected or set(parsed) != expected:
            sys.exit(f"Missing or extra axiom output in {file.name}: {expected ^ set(parsed)}")
        for key, names in parsed.items():
            if set(names) - ALLOW:
                sys.exit(f"Unexpected axioms for {key}: {names}")
        checked.update(parsed)
        print(f"  {file.name} passed, {len(parsed)} axiom reports", flush=True)
    need = {"IBWS.theoremA"} if args.only_a else MAIN | set(CONFIG["theorem_names"])
    if need - set(checked):
        sys.exit(f"Missing checks {need-set(checked)}")
    (logs / "axioms.json").write_text(json.dumps(checked, indent=2, sort_keys=True) + "\n")
    print(f"{len(checked)} declarations passed the axiom screen.", flush=True)


if __name__ == "__main__":
    main()
