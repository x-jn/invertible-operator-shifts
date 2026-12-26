# Verification record

These checks cover the Lean sources accompanying Hexagon submission
[2612.08090](https://hexagonmath.org/2612.08090). The submission identifier
records receipt. The [coverage table](coverage.tsv) distinguishes the
separate implication using Esterle and Volberg from the unconditional results.

## Build and applications

The check used Lean 4.37.1 (arm64 macOS, revision
`6be762c4573d467cf3159beda61a8e74cc269a36`) and Mathlib
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The clean checkout
reused the locked dependency cache and began with no project artifacts.
After inlining two auxiliary definitions in the compared statements to
match their exported expressions, Lake rebuilt the three affected modules.
The full default build and all eight applications passed on that revision.

| Command in `lean/` | Exit | Observation |
| --- | --- | --- |
| `lake --no-build build +Mathlib:olean` | 0 | 18,443 jobs up to date |
| `lake build` | 0 | 6,947 jobs, including IBWS and Solution |
| `lake env lean acceptance/AcceptA.lean` | 0 | 8 axiom reports |
| `lake env lean acceptance/AcceptB.lean` | 0 | 7 reports |
| `lake env lean acceptance/AcceptCompact.lean` | 0 | 10 reports |
| `lake env lean acceptance/AcceptHP.lean` | 0 | 4 reports |
| `lake env lean acceptance/AcceptStrong.lean` | 0 | 7 reports |
| `lake env lean acceptance/AcceptTruncation.lean` | 0 | 5 reports |
| `lake env lean acceptance/AcceptInterpolation.lean` | 0 | 10 reports |
| `lake env lean acceptance/AcceptRegistry.lean` | 0 | 8 reports |

The verification script traversed 118 local modules from Solution.
It found no dependency on Challenge. The independent specification
imports only Mathlib modules and has eight intentional placeholders.
Each application imports Solution and uses the theorem in an example.
All 59 distinct declarations report exactly `propext`, `Classical.choice`
and `Quot.sound`. Compare [the recorded output](axioms.json) with
`logs/axioms.json` after running `python3 -I tools/verify.py` at the
repository root. The axiom list does not describe explicit hypotheses.
The analytic-vector premise is visible in the type of the last target.

## Kernel comparison

Both `lake comparator --config comparator.json` and
`lake check --paranoid` exited with code 2 on macOS. Lake requires
Linux namespaces for its sandbox. On this local checkout,
`lake comparator --config comparator.json --inadvisably-no-sandbox`
exited with code 0. The default kernel accepted the solution and
Comparator matched all eight statements. The local unsandboxed
`lake check --paranoid --inadvisably-no-sandbox` also reported acceptance
by the Lean paranoid kernel. This record makes no claim of sandbox
isolation or registry approval. Use the sandboxed commands on Linux.

## File identities

The TeX file is self-contained. Run `pdflatex -no-shell-escape -halt-on-error main.tex`
twice in `paper/` to resolve the references. TeX distributions and timestamps
can change the PDF bytes. The following SHA-256 digests identify the files
included here.

```text
330f778135d33e85683086ab413b309412ac00385360c9b5ec36c4a2399eaba9  lean/Challenge.lean
7ff8d00c3bfca9226a537651b146c2886eb2eccc8e96aa6d59e6c8558398716c  lean/Solution.lean
2b04c01a7080a1ec80399b78ca266c998a01470d91ba7a4a432bca94d5aeeaa9  lean/lake-manifest.json
4ad921918f79e18105f4ca4efc7712e638012d5fffb3ad9051089832353d1168  lean/comparator.json
07d351a1f7d2c04d4962efeec3486ebb53e03121dbdea4c2bfaf9a9a0ba2da14  paper/main.tex
86215871dcffaa32a41361afada937bdb03ecb059fc2d86ca0e6046be4a6856b  paper/main.pdf
```
