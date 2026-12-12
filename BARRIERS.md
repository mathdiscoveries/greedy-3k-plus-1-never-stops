# Scope and Formalization Barriers: `greedy-3k-plus-1-never-stops` (`GreedyEgyptianOneModThree`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Formalization Status (16 of 16 Compared Theorems Pure-Kernel)

All 16 compared theorems in `Challenge.lean` (`comparator.json`: 10 main, 6 supporting) are proved in pure core Lean 4.35 with zero Mathlib imports, zero `sorry` outside `Challenge.lean`, zero `native_decide`, zero custom axioms, and zero external hypotheses (`external_hypotheses = []`). Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Explicitly Outside the Formalized Theorems (Open Problems and Excluded Scope)

1. **Two-ending staircase conjecture (open problem):** The conjecture that every positive rational `p / q` with `3 ∤ q` under the `1 mod 3` restricted greedy algorithm either terminates at `0` or enters the 22-class six-step staircase is open (supported only by finite computational censuses in the companion archive) and is not claimed or formalized as a theorem.
2. **Stein's odd-denominator case of Erdős Problem #282 (open problem):** Non-termination or termination of the greedy algorithm restricted to odd denominators (`1 mod 2`) remains open and is outside this package.
3. **Further progressions beyond `1 mod 3`, `1 mod 6`, and `5 mod 7`:** Additional arithmetic progressions scanned experimentally in the archival dossier are not part of the formalized theorem statements.

## Background Literature Attribution and Verification Boundary

- **R. L. Graham (1964)**, *"On finite sums of unit fractions"*, Proc. London Math. Soc. (3) 14 (1964), 193–207 (`https://doi.org/10.1112/plms/s3-14.2.193`), and **P. Erdős and R. L. Graham (1980)**, *"Old and new problems and results in combinatorial number theory"*, Monographies de L'Enseignement Mathématique 28, p. 30, Problem #282 (`https://zbmath.org/3675978`): cited as background motivation only. Neither primary text was directly inspected; both are relied on secondhand via `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/282.lean`) and Ilia Pauzner's PR #7716 (`https://github.com/google-deepmind/formal-conjectures/pull/7716`). No Lean theorem in this package assumes or invokes Graham's general representability criterion: every counterexample's finite distinct unit-fraction decomposition (`3/17`, `1/77`, `1/119` for `1 mod 3`; `1/77` for `1 mod 6`; `2/31` for `5 mod 7`) is verified explicitly inside the Lean 4 kernel.
- **Ilia Pauzner (`google-deepmind/formal-conjectures` PR #7716, opened 2026-11-01, unmerged; read in full):** Prior Lean 4 proof of non-termination for `1 mod 3` starting at `1/119` via a 6-class forward-invariant subset modulo `1050`. This package also proves and extends those `1 mod 3` results, reusing the `1/119` witness from Pauzner's PR #7716; no priority is claimed on `1 mod 3`.
