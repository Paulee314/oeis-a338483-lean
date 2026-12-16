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

public import A338483.Proof

/-!
# OEIS A338483: proved statement

The declaration below has the same name and type as in `Challenge.lean` (which this module does
not import). The definitions it uses are in `A338483/Defs.lean`, copied verbatim from the same
source. The proof is `A338483.disproof` in `A338483/Proof.lean`.
-/

@[expose] public section

/-- No term `a n` with `n > 0` is a prime greater than 31: the negation of Epoch AI's
`oeis_338483_conjecture_0`. -/
theorem oeis_338483_conjecture_0.disproof :
    ¬ (∃ n : ℕ, n > 0 ∧ Nat.Prime (a n) ∧ a n > 31) :=
  A338483.disproof

end
