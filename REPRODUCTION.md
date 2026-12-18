# Regular coverings of three-rank orders

Version 2 · 18 December 2026

This supplement checks the finite reduction at the heart of the NP-completeness argument. The question asks how many **different** full chains must occur. A chain used ten times contributes ten to the total and one to the support.

## What the formalization says

Read [Question.lean](formal/Question.lean) first. The outer ranks are indexed by a finite type `I` of size *m*. The middle rank uses `Option I`, with `none` representing the common root. The two branch systems are in [Branch.lean](formal/Branch.lean) and [TreeCover.lean](formal/TreeCover.lean). A legal triple chooses one vertex from each rank using the specified incidences. The two families of branch centers are disjoint.

[Seal.lean](formal/Seal.lean) proves `Review.certified : Review.results`. [Link.lean](formal/Link.lean) assembles four claims.

| Claim | Scope |
| --- | --- |
| `construction` | Two positive integer lists of common sum *m* can be realized when their lengths add to at most *m*. |
| `reduction` | For each realization with *m* positive, all necessary incidences have positive mass. A support budget of 3*m* − *b*, where *b* is the length of the right list, is feasible exactly when each left item can go wholly into a right bin with the prescribed totals. This holds both at scale one and with unrestricted positive total. |
| `partition` | With 3*q* items of sum *qd* and each strictly between *d*/4 and *d*/2, the threshold 3*qd* − *q* is feasible exactly when the items partition into *q* triples of sum *d*. This assumes *q* positive and *d* at least four. The proof covers every realization. |
| `faithful` | The path indices enumerate all legal triples bijectively. At every support budget, direct vertex counting agrees with the unrestricted model. |

[Minimum.lean](formal/Minimum.lean) puts multiplicities directly on legal triples. For *m* positive, `Review.minimum_direct` proves that scale one means total *m*(*m*+1) with uniform counts within each rank, at every support budget. The divisibility lemmas `direct_lcm` and `consecutive_lcm` give the lower bound. `minimum_attained` proves that some budget attains this total.

The interpretation as a ranked poset, the link to minimal LYM orders, input recognition, reduction size, the cited hardness of 3-PARTITION and membership in NP use written arguments. The general formula and equality test for three-rank minimal LYM orders are also written proofs. The formal results concern the constructed family.

In [Link.lean](formal/Link.lean), `Review.first` proves the construction, `Review.second` proves the threshold equivalence, `Review.third` specializes it to 3-Partition and `Review.fourth` proves the correspondence with direct vertex counts. These names are retained to match the exported proofs.

## Files and quick checks

Run commands from the directory containing `verify.py` with Python 3.11 or later. Keep assertions enabled. The source repository includes the proof modules, checks, checker configuration and expected digests. The release supplement also contains `evidence/` with the proof exports, printed statements and local run records. Run this first in either copy.

~~~sh
python -I -B verify.py audit
~~~

The audit checks the Lean import closure and any accompanying `SHA256SUMS` or `CHECKSUMS.txt` manifest. In the supplement it also compares the compiler reports, replay inventory, proof bytes and printed declarations to the recorded digests. This checks file consistency. The following steps re-run the computations.

### Integer examples and enumeration

~~~sh
python -I -B checks/test_height.py
python -E -s -B checks/exhaust.py
~~~

The first script constructs the two trees, recovers forced counts by leaf elimination, enumerates integer tables by dynamic programming and checks the resulting chain multiplicities. At target 13 the examples have total 702 and respective supports **76 and 77**. The script also compares the threshold with direct triple search on 136 multisets. It enlarges targets below four to ensure room for the centers.

The second script imports the local table solver. It tests normalized matching and each single-edge deletion on all adjacent diagrams of rank sizes 1 to 4. It combines the minimal diagrams and compares the local integer optimum with the block formula. Of 28,251 labelled three-rank diagrams, 4,334 attain the upper bound.

### Global optimization

For this optional comparison, the local run used Python 3.11.9, NumPy 2.2.1 and SciPy 1.16.3. Use a fresh output file for the detailed table.

~~~sh
python -I -B checks/test_height.py --milp
python -I -B checks/global_height.py ../regular-global.json
~~~

The second script independently enumerates the diagrams up to permutations within ranks. It minimizes support using all full chains and the vertex counts. The 101 representatives each give two problems, one with integer multiplicities summing to the least total and one with normalized masses. All 202 results agree with the formula. The script verifies the reconstructed feasible witnesses with rational arithmetic. Solver lower bounds are numerical. See `evidence/global_height.json` for all 101 rows.

## Lean source and kernel replay

Use [Lean 4.34.0](https://github.com/leanprover/lean4/tree/293d5d0c0c3f3dded4688b3ccd6a33939ac5102b), Git and a clean, built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/5ed2965256430c3649e86755f9576b54eca72435). The following commands use a POSIX shell with elan available. Use a fresh directory for Mathlib.

~~~sh
elan toolchain install leanprover/lean4:v4.34.0
git clone https://github.com/leanprover-community/mathlib4.git ../regular-mathlib
cd ../regular-mathlib
git checkout --detach 5ed2965256430c3649e86755f9576b54eca72435
lake exe cache get
cd -
export COVER_LEAN="$(elan which lean)"
export COVER_MATHLIB="$(cd ../regular-mathlib && pwd)"
python -I -B verify.py preflight
python -I -B verify.py build ../regular-build
~~~

In PowerShell, first save the folder containing `verify.py` with `$project = (Get-Location).Path` before cloning Mathlib. Run the installation and checkout commands through `lake exe cache get`. While inside the Mathlib checkout, use the following commands in place of `cd -` and the two `export` lines. Then run the two Python commands above.

~~~powershell
$env:COVER_MATHLIB = (Get-Location).Path
$env:COVER_LEAN = (elan which lean).Trim()
Set-Location -LiteralPath $project
~~~

All path variables must be absolute. `COVER_LEAN` points to the compiler executable in the toolchain. Set `COVER_CHECKER` separately if `leanchecker` is installed elsewhere. The script checks the compiler revision, [dependency pins](notices/sources.json) and tracked Git files. Use trusted dependency builds or build them from source. Revision checks alone cannot authenticate prebuilt objects.

Choose a new output directory outside this distribution. The build compiles all **14** proof modules with warnings as errors, validates **41** axiom reports and calls `leanchecker` on every project module. Only `propext`, `Classical.choice` and `Quot.sound` are permitted in those reports. Compare `rebuild.json` with `evidence/rebuild.json`. Compiler and object hashes can vary across platforms.

## Proof exports and controls

Build [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) at the linked commit with `cargo build --release --bin nanoda_bin`. Set `COVER_NANODA` to the resulting executable. To check the release supplement directly, run

~~~sh
python -I -B verify.py nanoda ../regular-read
~~~

This route needs no Lean installation. To regenerate both exports from the compiled sources, build [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) at the linked commit with `lake build lean4export`. Set `COVER_EXPORTER` to its executable, retain the build variables, then run

~~~sh
python -I -B verify.py nanoda ../regular-repeat --rebuilt ../regular-build
~~~

Use fresh output directories. [exports.json](checks/exports.json) gives the precise theorem lists, SHA-256 digests and checker settings. Both routes require matching proof bytes and printed declarations. Inspect any discrepancy before relying on a different export.

| Directory under `evidence/` | Target | Expected declarations |
| --- | --- | ---: |
| `reduction/` | `Review.certified` | 6,533 |
| `minimum/` | Four results in `Minimum.lean` | 5,644 |

These counts overlap. Each directory contains `proof.ndjson`, `nanoda.json`, `readback.txt` and `check.json`. Compare the printed statements against the paper. The driver replaces the last theorem's proof by its type in a disposable copy of each export. It requires rejection at the type comparison for `Review.certified` and `Review.minimum_attained` respectively.

### Additional check for the reduction

At [Lean4Lean commit 0048ed7](https://github.com/digama0/lean4lean/tree/0048ed71e784ecb5344de3c056cc415e8564f016), copy [Driver.lean](checks/Driver.lean) and [driver.toml](checks/driver.toml) into the checkout root. Build with `lake -f driver.toml build sealcheck`. Set `COVER_LEAN4LEAN` to the resulting executable. Back here, run

~~~sh
python -I -B verify.py lean4lean ../regular-build
~~~

The driver is a host program separate from the 14 mathematical modules. It replays `Review.certified` from a fresh environment. The reference run reported 5,991 additions. The four results in `Minimum.lean` have separate Lean kernel and Nanoda checks.

The supplied records describe local checks with an existing pinned toolchain. External reproduction and mathematical review remain distinct steps. Third-party license texts are in [notices/](notices/). They cover the respective Lean and library material in the exports and the Lean4Lean configuration adapted to build the driver.
