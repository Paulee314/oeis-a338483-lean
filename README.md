# OEIS A338483 in Lean: no prime term greater than 31

[![Lean build and axiom audit](https://github.com/Paulee314/oeis-a338483-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/Paulee314/oeis-a338483-lean/actions/workflows/lean.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25396582.svg)](https://doi.org/10.5281/zenodo.25396582) [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000128.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000128)

[A338483](https://oeis.org/A338483)(n) is the smallest number having exactly n smaller numbers with
the same number of divisors: 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 35, 38, 39, 46, 51, ... The OEIS
entry asks: are there prime terms greater than 31?

This repository proves in Lean 4 with Mathlib that there are none. The statement is
`oeis_338483_conjecture_0` from Epoch AI's OEIS Open benchmark
([source](https://github.com/epoch-research/LeanOpenProblems/blob/6d71225ff2a3793a48d85b46c8c329d6046c473d/apn/data/oeis/Isolated/oeis_338483_conjecture_0.lean)),
which asks for some n > 0 with a(n) prime and a(n) > 31. We prove its negation. The project is
registered with [Palomar](https://palomar-registry.org/) as
[PALOMAR-2026-12-22-000128](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000128),
which certifies commit `03e1c7f`.

| Lean name | Statement |
|---|---|
| `oeis_338483_conjecture_0.disproof` | `¬ ∃ n : ℕ, n > 0 ∧ Nat.Prime (a n) ∧ a n > 31` |

## The argument

Write τ(k) for the number of divisors of k and π(x) for the number of primes up to x.

1. **Reduction.** If a(n) = p is prime, then exactly n smaller numbers have two divisors, so
   n = π(p) − 1. Let q be the (n + 1)-th integer with exactly four divisors. Exactly n smaller
   numbers have four divisors, so a(n) ≤ q. It is therefore enough to show that for every prime
   p ≥ 37 at least π(p) integers below p have exactly four divisors: then q < p, contradicting
   a(n) = p. (For p ≤ 31 the primes really are terms, which is why the question starts at 31.)
2. **Primes below 30000.** A kernel computation (`decide +kernel`, in ten chunks of 3000) runs
   through 1..30000 with trial-division tests for "prime" and "exactly four divisors" and checks the
   inequality at every prime. Soundness lemmas connect the computable tests to `Nat.Prime` and
   `Nat.divisors`.
3. **Primes from 30000 on.** Write p = 2n + 1, so n ≥ 15000. Products s·r of two distinct primes
   s < r have exactly four divisors, and different pairs give different products. The numbers 2r
   with r a prime in (2, n] are π(n) − 1 such products, one fewer than the number of primes up
   to n. Of the remaining primes up to p, at most one is n + 1, and the rest lie in
   (n + 1, 2n + 1]. Each of those is at least n + 2, and their product is at most
   C(2n + 1, n) ≤ 4^n (Mathlib's primorial bound `primorial_add_le`), so there are at most
   n·log 4 / log(n + 2) of them (`upper_primes`). So π(p) is at most π(n) + 1 plus that count,
   and it is enough that the products s·r ≤ 2n, with s one of the 17 odd primes up to 61
   (3, 5, 7, 11, ..., 59, 61) and r a prime with s < r ≤ 2n/s, number at least two more than the
   primes in (n + 1, 2n + 1]. They do, by the lower bound π(2m)·log(2m) ≥ m·log 4 − log m
   (`pi_lower_even`), which follows from 4^m < m·C(2m, m) and C(2m, m) ≤ (2m)^π(2m). Two small
   numerical facts used here are also checked by `decide +kernel`: the sum of π(s) over those 17
   primes is 170 (`sum_pi_S`), and π(2) = 1 (`pi_two`).

The compared theorem and its main supporting results use only `propext`, `Classical.choice` and
`Quot.sound` (`AxiomAudit.lean`). No `native_decide`.

## Checks

* `lake build` at Lean v4.36.0-rc1 with Mathlib v4.36.0-rc1.
* The same proof, ported to Epoch AI's own checking setup for OEIS Open (formal-conjectures commit
  `67338a15`, Lean v4.27.0), was accepted by
  [Comparator](https://github.com/leanprover/comparator) against the benchmark's file, unchanged.
* A second agent session wrote a separate Lean proof of step 3, which built under Lean v4.33.1.
  That session did not inspect the proof in this repository. Its proof was later adapted into
  step 3 here, so it is an earlier version of that step and not a further verification of it.
* The fully elaborated theorem statement and its definitions were printed from `Challenge.lean` and
  from `Solution.lean` and were identical. This compares statements only, not proofs.

## Files

| Path | Content |
|---|---|
| `Challenge.lean` | The definitions and the statement, with `sorry`. This is the file to audit. |
| `Solution.lean` | The same declaration, proved. It does not import `Challenge.lean`. |
| `A338483/Defs.lean` | The definitions `tau`, `A047983_count` and `a`, copied verbatim from Epoch AI's file. |
| `A338483/Proof.lean` | The proof: reduction (`A338483`), finite check (`A338483F`), large range (`A338483T`). |
| `AxiomAudit.lean` | Prints the axioms of the main theorems. |
| `comparator.json`, `formalization.yaml` | Palomar metadata. |

## How this was made

The Lean code was written by Claude (Anthropic) agent sessions at the author's direction; the
informal argument came out of the same work. The author is not a professional mathematician. No
human expert has reviewed it.

## License

Apache-2.0. The definitions and statement are adapted from Epoch AI's OEIS Open benchmark
(Apache-2.0, "The Formal Conjectures Authors").
