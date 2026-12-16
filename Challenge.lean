/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Paul Lee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adaptation notice: the definitions `tau`, `A047983_count` and `a` and the statement are from
Epoch AI's OEIS Open benchmark, epoch-research/LeanOpenProblems,
`apn/data/oeis/Isolated/oeis_338483_conjecture_0.lean` (commit
`6d71225ff2a3793a48d85b46c8c329d6046c473d`). The definitions are copied verbatim. The import is
changed from `FormalConjectures.Util.ProblemImports` to `Mathlib`, and the benchmark's
`¬ (type_of% @oeis_338483_conjecture_0)` is written out.
-/
module

public import Mathlib

/-!
# OEIS A338483: are there prime terms greater than 31? (No.)

A338483(n) is the smallest number having exactly n smaller numbers with the same number of
divisors (<https://oeis.org/A338483>). The OEIS entry asks whether there are prime terms greater
than 31. Epoch AI's OEIS Open benchmark states the question as `oeis_338483_conjecture_0`:
`∃ n : ℕ, n > 0 ∧ Nat.Prime (a n) ∧ a n > 31`. The theorem below is its negation: no term with
n > 0 is a prime greater than 31.
-/

@[expose] public section

open Finset Nat Set

/-- The number of divisors function $\tau(n)$. -/
noncomputable def tau (n : ℕ) : ℕ := (Nat.divisors n).card

/--
$A047983(m)$ is the number of positive integers $k < m$ such that $\tau(k) = \tau(m)$.
-/
noncomputable def A047983_count (m : ℕ) : ℕ :=
  let tau_m := tau m
  -- Finset.Ico 1 m is the set of positive integers $k$ such that $1 \le k < m$.
  Finset.card ((Finset.Ico 1 m).filter (fun k : ℕ => tau k = tau_m))

/--
A338483: $a(n)$ is the smallest number having $n$ smaller numbers with the same number of divisors.
$A338483(n)$ is the smallest $m$ such that $A047983(m) = n$.
-/
noncomputable def a (n : ℕ) : ℕ :=
  -- sInf requires Classical.choice and returns the smallest element of the set.
  sInf {m : ℕ | A047983_count m = n}


/-- No term `a n` with `n > 0` is a prime greater than 31: the negation of Epoch AI's
`oeis_338483_conjecture_0`. -/
theorem oeis_338483_conjecture_0.disproof :
    ¬ (∃ n : ℕ, n > 0 ∧ Nat.Prime (a n) ∧ a n > 31) := by
  sorry

end
