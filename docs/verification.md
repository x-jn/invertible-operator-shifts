# Verification record

These checks cover the second submission of
[Hexagon 2612.08090](https://hexagonmath.org/2612.08090).
The [coverage table](coverage.tsv) records the direct proof and the
alternative argument using Esterle and Volberg separately.

## Build and applications

The check used Lean 4.37.1 (arm64 macOS, revision
`6be762c4573d467cf3159beda61a8e74cc269a36`) and Mathlib
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The clean verification checkout
reused the locked dependency cache. After the first version was checked,
Lake built the 26 new modules and all affected dependencies for this revision.
The full default build and all eight acceptance files passed.

| Command in `lean/` | Exit | Observation |
| --- | --- | --- |
| `lake --no-build build +Mathlib:olean` | 0 | 18,443 jobs up to date |
| `lake build` | 0 | 6,999 jobs, including IBWS and Solution |
| `lake env lean acceptance/AcceptA.lean` | 0 | 8 axiom reports |
| `lake env lean acceptance/AcceptB.lean` | 0 | 7 reports |
| `lake env lean acceptance/AcceptCompact.lean` | 0 | 10 reports |
| `lake env lean acceptance/AcceptHP.lean` | 0 | 4 reports |
| `lake env lean acceptance/AcceptStrong.lean` | 0 | 7 reports |
| `lake env lean acceptance/AcceptTruncation.lean` | 0 | 5 reports |
| `lake env lean acceptance/AcceptInterpolation.lean` | 0 | 15 reports |
| `lake env lean acceptance/AcceptRegistry.lean` | 0 | 9 reports |

The verification script traversed 144 local modules from Solution.
It found no dependency on Challenge. The independent specification
imports only Mathlib modules and has nine intentional placeholders.
Each application imports Solution and uses the theorem in an example.
All 65 distinct declarations report exactly `propext`, `Classical.choice`
and `Quot.sound`. Compare [the recorded output](axioms.json) with
`logs/axioms.json` after running `python3 -I tools/verify.py` at the
repository root. The axiom list does not describe explicit hypotheses.
In particular, the interpolation target now asserts trivial hyperinvariance
directly. Only the alternative proof in `IBWS.Interp.curve_separates`
takes the analytic-vector hypothesis.

## Kernel comparison

Both `lake comparator --config comparator.json` and
`lake check --paranoid` exited with code 2 on macOS. Lake requires
Linux namespaces for its sandbox. On this local checkout,
`lake comparator --config comparator.json --inadvisably-no-sandbox`
exited with code 0. The default kernel accepted the solution and
Comparator matched all nine statements. This local check provides no sandbox
isolation. Use the sandboxed commands on Linux. The
[first version's full preflight](https://github.com/x-jn/invertible-operator-shifts/actions/runs/51882970451)
applies only to that revision. Preflight and registry review are separate.

## File identities

The TeX file is self-contained. Run `pdflatex -no-shell-escape -halt-on-error main.tex`
twice in `paper/` to resolve the references. TeX distributions and timestamps
can change the PDF bytes. The following SHA-256 digests identify the files
included here.

```text
8805c0b9b11b1b53628465d2a9d978affded422bcb0ae590b8f59ee4014e614b  lean/Challenge.lean
752b47c7e7b4e39f2df02df235c5e47951631a171a24b15df9eb291688b1a702  lean/Solution.lean
2b04c01a7080a1ec80399b78ca266c998a01470d91ba7a4a432bca94d5aeeaa9  lean/lake-manifest.json
3c5b20c30dc3c66a98175df8b2a37c8b327dde42f6d8c2c37149e9ea3dcf4123  lean/comparator.json
b430eff271a28094027555e11017dafb66f5b180f172c902c753177a89793bae  paper/main.tex
3e3c07031fa96efe959f5697e8e69d7193d4503c33f52b305947c88bd9298c2a  paper/main.pdf
```
