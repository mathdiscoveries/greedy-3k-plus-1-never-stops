# Greedy 3k+1 Egyptian fractions (anticipated by PR #7716)

Pure core Lean 4.35 (zero Mathlib imports) formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/greedy-3k-plus-1-never-stops
- **Repository:** https://github.com/mathdiscoveries/greedy-3k-plus-1-never-stops
- **License:** Apache-2.0

## Build and Check

```bash
lake build GreedyEgyptianOneModThree
lake env lean GreedyEgyptianOneModThree/Verify.lean
lake build Solution
```

Each `#print axioms` line emitted by `GreedyEgyptianOneModThree/Verify.lean` matches the committed transcript `GreedyEgyptianOneModThree/axioms.out` and uses only `propext`, `Classical.choice`, and `Quot.sound`.

`Challenge.lean` holds the intentional Palomar Comparator `sorry` placeholders for the 16 compared theorem statements (10 main, 6 auxiliary), while `Solution.lean` and the audited library (`GreedyEgyptianOneModThree/`, 78 public theorems and lemmas verified in `GreedyEgyptianOneModThree/Verify.lean`) contain zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Palomar Comparator checks `Solution.lean` against `Challenge.lean` after submission.

## Scope Boundary

- **Proved in Lean 4 (16 of 16 solution signatures match `Challenge.lean`):** Prime-power characterization of the 22-class `1 mod 3` trap modulo `1050`; strict growth of the chosen denominators along every infinite memoryless orbit from `p/q`, and transfer of non-termination from the memoryless to the distinct-denominator rule, for natural numbers `c, k, p, q` with `0 < c`, `0 < k`, `0 < q`, `c * p < q` and `k * p ≤ q`; elementary single-step, four-step, and modulo-`5` staircase lemmas for `Q = 6c - 1`; periodic `1, 2, 3, 4, 5, 6` lowest-terms staircase closure on all 22 classes; non-termination witnesses `3/17`, `1/77`, and `1/119` for `1 mod 3` with explicit finite distinct unit-fraction decompositions; `1 mod 6` non-termination and common `1 mod 3` / `1 mod 6` shared-orbit theorem on all 22 trap classes and `3/17` plus a 5-term `1 mod 6` decomposition of `1/77`; the `5 mod 7` companion trap modulo `5439` (`{5254, 5401}`) with its seven-phase lowest-terms staircase `1, 1, 3, 7, 1, 3, 1`, witness `2/31`, and an explicit 8-term decomposition; and the `1 mod 3` term-count residue law `|ds| * q ≡ p (mod 3)`.
- **Explicitly outside the formalized theorems (see `BARRIERS.md`):** The wider two-ending staircase conjecture (open; checked computationally only on finite censuses, such as the one in Section 6 of the companion paper), Stein's odd-denominator case of Erdős Problem #282 (open), and traps, non-terminating starts and finite decompositions for progressions other than `1 mod 3`, `1 mod 6`, and `5 mod 7`.

The companion paper reports its separate statement comparison in Section 5. Proposition 14 states both directions of the residue criterion and Theorem 15 includes the start `3/17`.

## Prior Work and Antecedents

- **Ilia Pauzner**, *`google-deepmind/formal-conjectures` PR #7716* (`https://github.com/google-deepmind/formal-conjectures/pull/7716`, opened 2026-11-01, unmerged; read in full) — Prior Lean 4 proof of the negative answer to Erdős Problem #282 for denominators `1 mod 3` on `1/119` using a 6-class forward-invariant subset modulo `1050` and the six-step staircase. This formalization also proves and extends those `1 mod 3` results, reusing the `1/119` witness from Pauzner's PR #7716; no priority is claimed on `1 mod 3`. The readable write-up linked from the pull request already records that on its six classes every chosen denominator is congruent to 1 modulo 6; what is added for `1 mod 6` is the statement for that progression, the other 16 classes, and the start `3/17`. Alongside the `1/119` witness, this Lean package proves the full 22-class `1 mod 3` trap, witnesses `3/17` and `1/77`, the elementary staircase lemmas, the `1 mod 6` corollary and common-orbit theorem, the distinct `5 mod 7` companion (`2/31`, modulo `5439`, seven-phase lowest-terms staircase), and the `1 mod 3` term-count residue law.
- **The Formal Conjectures Authors**, *`FormalConjectures/ErdosProblems/282.lean`* (`https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/282.lean`) — Upstream Lean 4 statement of Erdős Problem #282 and its Graham arithmetic-progression variant (read in full; the proof in PR #7716 remained unmerged and `erdos_282.variants.graham` still used `sorry` on `main` as of 2026-12-11).
- **P. Erdős and R. L. Graham**, *"Old and new problems and results in combinatorial number theory"* (`https://zbmath.org/3675978`, Monographies de L'Enseignement Mathématique 28, 1980, p. 31 as cited in Pauzner's write-ups, Problem #282, `Zbl 0434.10001`) — Background source posing Erdős Problem #282 on termination of the greedy Egyptian fraction algorithm restricted to arithmetic progressions (primary 1980 text not directly inspected; relied on secondhand via `google-deepmind/formal-conjectures` Problem #282 and Pauzner PR #7716).
- **R. L. Graham**, *"On finite sums of unit fractions"* (`https://doi.org/10.1112/plms/s3-14.2.193`, Proc. London Math. Soc. (3) 14, 1964, 193–207) — Background source characterizing finite distinct unit-fraction representability in arithmetic progressions (primary 1964 text not directly inspected; relied on secondhand via Erdős and Graham (1980), `google-deepmind/formal-conjectures` Problem #282, and Pauzner PR #7716; every finite distinct decomposition in this formalization is checked directly in Lean 4 rather than invoking Graham's general criterion).
- **Md Mahfooz**, *"Odd Greedy Expansions for 6/b: Congruence Bounds, Modular Replay, and Long Staircases"* (`https://doi.org/10.5281/zenodo.24692195`, Zenodo, 2026-11-30; read in full) — Computational background for the companion paper only: its Theorem 2 gives, for odd denominators, the modular replay that the paper's census uses for `1 mod 3`. No theorem of this package rests on it, and it treats neither the traps nor the three progressions of this package.
- **Yi Yu**, *"Erdős Problem 282: A Gap Criterion for Greedy Egyptian-Fraction Termination"* (`https://doi.org/10.5281/zenodo.24719208`, Zenodo, 2026-12-01; read in full) — A sufficient gap condition for termination. A full class `a mod d` meets it only if `d` divides `a`, so it does not cover the three progressions of this package.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
