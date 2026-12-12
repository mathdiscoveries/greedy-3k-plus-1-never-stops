# Non-Termination of Restricted Greedy Egyptian Fractions in 1 mod 3, 1 mod 6, and 5 mod 7 (Erdős Problem #282)

Pure core Lean 4.35 (zero Mathlib imports) formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page (planned):** https://mathdiscoveries.org/results/greedy-3k-plus-1-never-stops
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

- **Proved in Lean 4 (16 of 16 compared claims exact):** Prime-power characterization of the 22-class `1 mod 3` trap modulo `1050`; strict denominator growth and memoryless-to-distinct transfer (`c * p < q`, `k * p ≤ q`); elementary single-step, four-step, and modulo-`5` staircase lemmas for `Q = 6c - 1`; periodic `1, 2, 3, 4, 5, 6` lowest-terms staircase closure on all 22 classes; non-termination witnesses `3/17`, `1/77`, and `1/119` for `1 mod 3` with explicit finite distinct unit-fraction decompositions; `1 mod 6` non-termination and common `1 mod 3` / `1 mod 6` shared-orbit theorem on all 22 trap classes and `3/17` plus a 5-term `1 mod 6` decomposition of `1/77`; the `5 mod 7` companion trap modulo `5439` (`{5254, 5401}`) with its seven-phase lowest-terms staircase `1, 1, 3, 7, 1, 3, 1`, witness `2/31`, and an explicit 8-term decomposition; and the `1 mod 3` term-count residue law `|ds| * q ≡ p (mod 3)`.
- **Explicitly outside the formalized theorems (see `BARRIERS.md`):** The wider two-ending staircase conjecture (open; checked computationally only on finite censuses in the archive dossier), Stein's odd-denominator case of Erdős Problem #282 (open), and further unreviewed progressions beyond `5 mod 7`.

## Prior Work and Antecedents

- **Ilia Pauzner**, *`google-deepmind/formal-conjectures` PR #7716* (`https://github.com/google-deepmind/formal-conjectures/pull/7716`, opened 2026-11-01, unmerged; read in full) — Prior Lean 4 proof of the negative answer to Erdős Problem #282 for denominators `1 mod 3` on `1/119` using a 6-class forward-invariant subset modulo `1050` and the six-step staircase. This formalization also proves and extends those `1 mod 3` results, reusing the `1/119` witness from Pauzner's PR #7716; no priority is claimed on `1 mod 3`. Alongside the `1/119` witness, it proves the full 22-class `1 mod 3` trap, witnesses `3/17` and `1/77`, the elementary staircase lemmas, the `1 mod 6` corollary and common-orbit theorem, the distinct `5 mod 7` companion (`2/31`, modulo `5439`, seven-phase lowest-terms staircase), and the `1 mod 3` term-count residue law.
- **The Formal Conjectures Authors**, *`FormalConjectures/ErdosProblems/282.lean`* (`https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/282.lean`) — Upstream Lean 4 statement of Erdős Problem #282 and its Graham arithmetic-progression variant (read in full; `erdos_282.variants.graham` remained unmerged with `sorry` on `main` as of 2026-12-11).
- **P. Erdős and R. L. Graham**, *"Old and new problems and results in combinatorial number theory"* (`https://zbmath.org/3675978`, Monographies de L'Enseignement Mathématique 28, 1980, p. 30, Problem #282, `Zbl 0434.10001`) — Background source posing Erdős Problem #282 on termination of the greedy Egyptian fraction algorithm restricted to arithmetic progressions (primary 1980 text not directly inspected; relied on secondhand via `google-deepmind/formal-conjectures` Problem #282 and Pauzner PR #7716).
- **R. L. Graham**, *"On finite sums of unit fractions"* (`https://doi.org/10.1112/plms/s3-14.2.193`, Proc. London Math. Soc. (3) 14, 1964, 193–207) — Background source characterizing finite distinct unit-fraction representability in arithmetic progressions (primary 1964 text not directly inspected; relied on secondhand via Erdős and Graham (1980), `google-deepmind/formal-conjectures` Problem #282, and Pauzner PR #7716; every finite distinct decomposition in this formalization is checked directly in Lean 4 rather than invoking Graham's general criterion).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
