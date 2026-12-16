/-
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
-/
module

public import A338483.Defs

/-!
# OEIS A338483: no prime term greater than 31

Outline.

1. `A338483.disproof_of_key`: if `a n` is a prime `p > 31` with `n > 0`, then `n = π(p) - 1`
   (`count_prime`), and `a n ≤` the n-th integer with exactly four divisors. So it suffices to
   show `Key`: for every prime `p ≥ 37`, at least `π(p)` integers in `[1, p)` have exactly four
   divisors.
2. `A338483F`: `Key` for `37 ≤ p < 30000` by a kernel-checked scan (`decide +kernel`, ten chunks
   of 3000 so that kernel memory stays small), with soundness lemmas for the computable
   primality and four-divisor tests.
3. `A338483T.key_large`: `Key` for `p = 2n + 1 ≥ 30000`. The products `2r` (`r` prime in `(2, n]`)
   match the primes up to `n`. The primes in `(n + 1, 2n + 1]` are at most `n log 4 / log (n + 2)`
   (`upper_primes`), and the products `s r` with `s ∈ {3, …, 61}` outnumber them, by the lower
   bound for `π(2m)` from the central binomial coefficient (`pi_lower_even`).
4. `A338483.key` and the hypothesis-free `A338483.disproof`.

Standard axioms only; no `native_decide`.
-/

@[expose] public section

open Finset Nat

namespace A338483

/-- The counting inequality the disproof rests on. -/
def Key : Prop :=
  ∀ p : ℕ, p.Prime → 37 ≤ p → Nat.primeCounting p ≤ ((Finset.Ico 1 p).filter (fun k => tau k = 4)).card

lemma tau_eq_two_iff (k : ℕ) : tau k = 2 ↔ k.Prime := by
  constructor
  · intro h
    unfold tau at h
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with hk | hk
      · interval_cases k <;> simp at h
      · exact hk
    have hsub : ({1, k} : Finset ℕ) ⊆ k.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by omega)
      · exact Nat.mem_divisors_self _ (by omega)
    have hcard : ({1, k} : Finset ℕ).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have heq : ({1, k} : Finset ℕ) = k.divisors :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h, hcard])
    refine Nat.prime_def.mpr ⟨hk2, fun m hm => ?_⟩
    have : m ∈ k.divisors := Nat.mem_divisors.mpr ⟨hm, by omega⟩
    rw [← heq] at this
    simpa using this
  · intro hp
    unfold tau
    rw [Nat.Prime.divisors hp, Finset.card_insert_of_notMem (by simp; exact hp.one_lt.ne),
      Finset.card_singleton]

/-- For a prime `p`, the count is the number of primes below `p`. -/
lemma count_prime (p : ℕ) (hp : p.Prime) : A047983_count p = Nat.primeCounting' p := by
  unfold A047983_count
  simp only
  rw [(tau_eq_two_iff p).mpr hp, ← Nat.primesBelow_card_eq_primeCounting']
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ico, Nat.mem_primesBelow, tau_eq_two_iff]
  constructor
  · rintro ⟨⟨_, hk⟩, hkp⟩; exact ⟨hk, hkp⟩
  · rintro ⟨hk, hkp⟩; exact ⟨⟨hkp.one_lt.le, hk⟩, hkp⟩

/-- Counting numbers with four divisors below `x`, as `Nat.count`. -/
lemma filter_four_eq_count (x : ℕ) :
    ((Finset.Ico 1 x).filter (fun k => tau k = 4)).card = Nat.count (fun k => tau k = 4) x := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hk⟩, h⟩; exact ⟨hk, h⟩
  · rintro ⟨hk, h⟩
    refine ⟨⟨?_, hk⟩, h⟩
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [tau] at h
    · exact hpos

theorem disproof_of_key (hK : Key) : ¬ ∃ n : ℕ, n > 0 ∧ Nat.Prime (a n) ∧ a n > 31 := by
  rintro ⟨n, -, hp, h31⟩
  -- the defining set is nonempty (else `a n = 0`), so `a n` belongs to it
  have hne : ({m : ℕ | A047983_count m = n} : Set ℕ).Nonempty := by
    rcases Set.eq_empty_or_nonempty {m : ℕ | A047983_count m = n} with h | h
    · exfalso
      have h0 : a n = 0 := by
        unfold a
        rw [h]
        exact Nat.sInf_empty
      omega
    · exact h
  have hmem : A047983_count (a n) = n := Nat.sInf_mem hne
  obtain ⟨p, hpa⟩ : ∃ p, a n = p := ⟨_, rfl⟩
  rw [hpa] at hp h31 hmem
  rw [count_prime p hp] at hmem
  -- `π p = π' p + 1 = n + 1`
  have hpi : Nat.primeCounting p = n + 1 := by
    show Nat.count Nat.Prime (p + 1) = n + 1
    rw [Nat.count_succ_eq_succ_count hp, ← hmem]
    rfl
  have h37 : 37 ≤ p := by
    by_contra h
    push Not at h
    interval_cases p <;> first | omega | norm_num at hp
  have hcount : n < Nat.count (fun k => tau k = 4) p := by
    have := hK p hp h37
    rw [hpi, filter_four_eq_count] at this
    omega
  -- the `(n+1)`-th number with four divisors lies below `p` and has count `n`
  have hmlt : Nat.nth (fun k => tau k = 4) n < p := Nat.nth_lt_of_lt_count hcount
  have hfin : ∀ hf : (Set.ofPred (fun k => tau k = 4)).Finite, n < hf.toFinset.card := by
    intro hf
    have := Nat.count_le_card hf p
    omega
  have hm4 : tau (Nat.nth (fun k => tau k = 4) n) = 4 := Nat.nth_mem n hfin
  have hcm : Nat.count (fun k => tau k = 4) (Nat.nth (fun k => tau k = 4) n) = n :=
    Nat.count_nth hfin
  have hmS : A047983_count (Nat.nth (fun k => tau k = 4) n) = n := by
    unfold A047983_count
    simp only [hm4]
    rw [filter_four_eq_count, hcm]
  have : a n ≤ Nat.nth (fun k => tau k = 4) n := Nat.sInf_le hmS
  omega

end A338483


/-!
# A338483, finite range: kernel-checked counting for primes `37 ≤ p ≤ M`

Computable trial-division primality `isP`, a sound test `is4` for "exactly four divisors",
and a single linear scan `scan` that checks `#{primes ≤ p} ≤ #{k < p : is4 k}` at every prime
`37 ≤ p < M`. Correctness lemmas turn `scan … = true` (checked by `decide +kernel`) into the
statement about `Nat.primeCounting` and `Nat.divisors`.
-/

namespace A338483F

/-- Trial division: `true` iff no `d' ∈ [d, ⌊√n⌋]` divides `n` (given enough fuel). -/
def trial (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 => if n < d * d then true else if n % d = 0 then false else trial n (d + 1) f

def isP (n : ℕ) : Bool := 2 ≤ n && trial n 2 n

lemma trial_true_imp {n d f : ℕ} (h : trial n d f = true) (hf : n < (d + f) * (d + f)) :
    ∀ e, d ≤ e → e * e ≤ n → ¬ e ∣ n := by
  induction f generalizing d with
  | zero =>
    intro e hde hee
    simp at hf
    nlinarith
  | succ f ih =>
    intro e hde hee hdiv
    unfold trial at h
    by_cases h1 : n < d * d
    · nlinarith
    · simp only [h1, ite_false] at h
      by_cases h2 : n % d = 0
      · simp [h2] at h
      · simp only [h2, ite_false] at h
        rcases Nat.eq_or_lt_of_le hde with rfl | hlt
        · exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih h (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hf) e hlt hee hdiv

lemma trial_of_noDiv {n d f : ℕ} (h : ∀ e, d ≤ e → e * e ≤ n → ¬ e ∣ n) : trial n d f = true := by
  induction f generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold trial
    by_cases h1 : n < d * d
    · simp [h1]
    · have h2 : n % d ≠ 0 := fun h0 => h d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0)
      simp only [h1, h2, ite_false]
      exact ih (fun e he => h e (by omega))

lemma isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  unfold isP
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, ht⟩
    have hnd := trial_true_imp ht (by nlinarith)
    rw [Nat.prime_def_minFac]
    refine ⟨h2, ?_⟩
    by_contra hne
    have hmin : (Nat.minFac n) ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) (by
      intro hp; exact hne (Nat.Prime.minFac_eq hp))
    have hge : 2 ≤ Nat.minFac n := (Nat.minFac_prime (by omega)).two_le
    exact hnd _ hge (by nlinarith [hmin]) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, trial_of_noDiv ?_⟩
    intro e he hee hdiv
    rcases (Nat.dvd_prime hp).mp hdiv with h | h
    · omega
    · subst h; nlinarith [hp.two_le]


/-- Smallest `d' ≥ d` with `d' ∣ n` and `d' * d' ≤ n`, or `0` if none (given enough fuel). -/
def firstDiv (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | d, f + 1 => if n < d * d then 0 else if n % d = 0 then d else firstDiv n (d + 1) f

lemma firstDiv_dvd {n d f : ℕ} (h : firstDiv n d f ≠ 0) : firstDiv n d f ∣ n := by
  induction f generalizing d with
  | zero => simp [firstDiv] at h
  | succ f ih =>
    unfold firstDiv at h ⊢
    by_cases h1 : n < d * d
    · simp [h1] at h
    · simp only [h1, ite_false] at h ⊢
      by_cases h2 : n % d = 0
      · simp only [h2, ite_true]; exact Nat.dvd_of_mod_eq_zero h2
      · simp only [h2, ite_false] at h ⊢; exact ih h

/-- Sound test for "exactly four divisors": `n = d * e` with `d ≠ e` primes, or `n = d ^ 3`. -/
def is4 (n : ℕ) : Bool :=
  let d := firstDiv n 2 n
  d != 0 && isP d && ((isP (n / d) && d != n / d) || n / d == d * d)

lemma tau_of_is4 {n : ℕ} (h : is4 n = true) : (Nat.divisors n).card = 4 := by
  unfold is4 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨hd0, hdp⟩, hrest⟩ := h
  set d := firstDiv n 2 n with hd
  have hdvd : d ∣ n := firstDiv_dvd hd0
  have hdP : d.Prime := (isP_iff d).mp hdp
  have hn : n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
  rcases hrest with ⟨hep, hne⟩ | hcube
  · have heP : (n / d).Prime := (isP_iff _).mp hep
    rw [hn, Nat.Coprime.card_divisors_mul ((Nat.coprime_primes hdP heP).mpr hne),
      Nat.Prime.divisors hdP, Nat.Prime.divisors heP]
    rw [Finset.card_insert_of_notMem (by simp; exact hdP.one_lt.ne),
      Finset.card_insert_of_notMem (by simp; exact heP.one_lt.ne)]
    simp
  · have h3 : n = d ^ 3 := by rw [hn, hcube]; ring
    rw [h3, Nat.divisors_prime_pow hdP, Finset.card_map, Finset.card_range]

/-- One linear pass: at every prime `37 ≤ k` below `k + fuel`, compare running counts. -/
def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f + 1, k, cP, c4 =>
    let cP' := if isP k then cP + 1 else cP
    (!(isP k && decide (37 ≤ k)) || decide (cP' ≤ c4)) &&
      scan f (k + 1) cP' (if is4 k then c4 + 1 else c4)

lemma scan_spec (f k : ℕ)
    (h : scan f k (Nat.count (fun j => isP j = true) k) (Nat.count (fun j => is4 j = true) k) = true) :
    ∀ j, k ≤ j → j < k + f → isP j = true → 37 ≤ j →
      Nat.count (fun j => isP j = true) (j + 1) ≤ Nat.count (fun j => is4 j = true) j := by
  induction f generalizing k with
  | zero => intro j hkj hj; omega
  | succ f ih =>
    intro j hkj hj hP h37
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not] at h
    obtain ⟨hk, hrest⟩ := h
    have e1 : (if isP k = true then Nat.count (fun j => isP j = true) k + 1
        else Nat.count (fun j => isP j = true) k) = Nat.count (fun j => isP j = true) (k + 1) := by
      rw [Nat.count_succ]; split_ifs <;> simp
    have e2 : (if is4 k = true then Nat.count (fun j => is4 j = true) k + 1
        else Nat.count (fun j => is4 j = true) k) = Nat.count (fun j => is4 j = true) (k + 1) := by
      rw [Nat.count_succ]; split_ifs <;> simp
    rw [e1, e2] at hrest
    rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
    · rw [e1] at hk
      rcases hk with (h1 | h1) | h1
      · exact absurd hP (by simp [h1])
      · omega
      · exact h1
    · exact ih (k + 1) hrest j hlt (by omega) hP h37

/-- The finite range of `Key`, from one `scan` evaluation. -/
theorem key_of_scan (M : ℕ) (h : scan M 0 0 0 = true) :
    ∀ p, p < M → p.Prime → 37 ≤ p →
      Nat.primeCounting p ≤ ((Finset.Ico 1 p).filter (fun k => (Nat.divisors k).card = 4)).card := by
  intro p hpM hp h37
  have hsp := scan_spec M 0 (by simpa using h) p (Nat.zero_le _) (by omega) ((isP_iff p).mpr hp) h37
  have hpi : Nat.primeCounting p = Nat.count (fun j => isP j = true) (p + 1) := by
    rw [Nat.primeCounting, Nat.primeCounting']
    congr 1
    funext j
    simp [isP_iff]
  rw [hpi]
  refine hsp.trans ?_
  rw [Nat.count_eq_card_filter_range]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  have h4 := tau_of_is4 hk.2
  simp only [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨?_, hk.1⟩, h4⟩
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp at h4
  · exact hpos

theorem scan_small : scan 3000 0 0 0 = true := by decide +kernel


/-! ### Chunked scan

`decide +kernel` on `scan 30000 0 0 0` needs about 14 GB of memory in the kernel. `run` is `scan`
with the running counts returned, so the range `[0, 30000)` is checked in ten kernel-checked chunks
of 3000 and glued together by `run_trans`. -/

/-- Like `scan`, but returns the final counts (or `none` if some check fails). -/
def run : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, cP, c4 => some (cP, c4)
  | f + 1, k, cP, c4 =>
    if (!(isP k && decide (37 ≤ k)) || decide ((if isP k then cP + 1 else cP) ≤ c4)) = true then
      run f (k + 1) (if isP k then cP + 1 else cP) (if is4 k then c4 + 1 else c4)
    else none

lemma run_add (f1 f2 k a b c d : ℕ) (h1 : run f1 k a b = some (c, d)) :
    run (f1 + f2) k a b = run f2 (k + f1) c d := by
  induction f1 generalizing k a b with
  | zero =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp
  | succ f ih =>
    rw [show f + 1 + f2 = (f + f2) + 1 by omega]
    rw [run] at h1
    rw [run]
    generalize (if isP k = true then a + 1 else a) = a' at h1 ⊢
    generalize (if is4 k = true then b + 1 else b) = b' at h1 ⊢
    split_ifs at h1 ⊢ with hc
    · rw [ih _ _ _ h1, show k + 1 + f = k + (f + 1) by omega]

lemma run_trans {f1 f2 k a b c d e g : ℕ} (h1 : run f1 k a b = some (c, d))
    (h2 : run f2 (k + f1) c d = some (e, g)) : run (f1 + f2) k a b = some (e, g) :=
  (run_add f1 f2 k a b c d h1).trans h2

lemma run_trans' {f1 f2 f k k' a b c d e g : ℕ} (hf : f1 + f2 = f) (hk : k + f1 = k')
    (h1 : run f1 k a b = some (c, d)) (h2 : run f2 k' c d = some (e, g)) :
    run f k a b = some (e, g) := by
  subst hf hk; exact run_trans h1 h2

lemma run_spec (f k x y : ℕ)
    (h : run f k (Nat.count (fun j => isP j = true) k) (Nat.count (fun j => is4 j = true) k) =
      some (x, y)) :
    ∀ j, k ≤ j → j < k + f → isP j = true → 37 ≤ j →
      Nat.count (fun j => isP j = true) (j + 1) ≤ Nat.count (fun j => is4 j = true) j := by
  induction f generalizing k with
  | zero => intro j hkj hj; omega
  | succ f ih =>
    intro j hkj hj hP h37
    have e1 : (if isP k = true then Nat.count (fun j => isP j = true) k + 1
        else Nat.count (fun j => isP j = true) k) = Nat.count (fun j => isP j = true) (k + 1) := by
      rw [Nat.count_succ]; split_ifs <;> simp
    have e2 : (if is4 k = true then Nat.count (fun j => is4 j = true) k + 1
        else Nat.count (fun j => is4 j = true) k) = Nat.count (fun j => is4 j = true) (k + 1) := by
      rw [Nat.count_succ]; split_ifs <;> simp
    simp only [run] at h
    rw [e1, e2] at h
    split_ifs at h with hc
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_true_eq, decide_eq_false_iff_not] at hc
      rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
      · rcases hc with (h1 | h1) | h1
        · exact absurd hP (by simp [h1])
        · omega
        · exact h1
      · exact ih (k + 1) h j hlt (by omega) hP h37

/-- The finite range of `Key`, from one `run` evaluation. -/
theorem key_of_run (M x y : ℕ) (h : run M 0 0 0 = some (x, y)) :
    ∀ p, p < M → p.Prime → 37 ≤ p →
      Nat.primeCounting p ≤ ((Finset.Ico 1 p).filter (fun k => (Nat.divisors k).card = 4)).card := by
  intro p hpM hp h37
  have hsp := run_spec M 0 x y (by simpa using h) p (Nat.zero_le _) (by omega)
    ((isP_iff p).mpr hp) h37
  have hpi : Nat.primeCounting p = Nat.count (fun j => isP j = true) (p + 1) := by
    rw [Nat.primeCounting, Nat.primeCounting']
    congr 1
    funext j
    simp [isP_iff]
  rw [hpi]
  refine hsp.trans ?_
  rw [Nat.count_eq_card_filter_range]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  have h4 := tau_of_is4 hk.2
  simp only [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨?_, hk.1⟩, h4⟩
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp at h4
  · exact hpos

theorem run_c0 : run 3000 0 0 0 = some (430, 831) := by decide +kernel
theorem run_c1 : run 3000 3000 430 831 = some (783, 1608) := by decide +kernel
theorem run_c2 : run 3000 6000 783 1608 = some (1117, 2365) := by decide +kernel
theorem run_c3 : run 3000 9000 1117 2365 = some (1438, 3109) := by decide +kernel
theorem run_c4 : run 3000 12000 1438 3109 = some (1754, 3842) := by decide +kernel
theorem run_c5 : run 3000 15000 1754 3842 = some (2064, 4565) := by decide +kernel
theorem run_c6 : run 3000 18000 2064 4565 = some (2360, 5302) := by decide +kernel
theorem run_c7 : run 3000 21000 2360 5302 = some (2668, 5992) := by decide +kernel
theorem run_c8 : run 3000 24000 2668 5992 = some (2961, 6711) := by decide +kernel
theorem run_c9 : run 3000 27000 2961 6711 = some (3245, 7432) := by decide +kernel

theorem run_30000 : run 30000 0 0 0 = some (3245, 7432) := by
  have h8 : run 6000 24000 2668 5992 = some (3245, 7432) :=
    run_trans' (by norm_num) (by norm_num) run_c8 run_c9
  have h7 : run 9000 21000 2360 5302 = some (3245, 7432) :=
    run_trans' (by norm_num) (by norm_num) run_c7 h8
  have h6 : run 12000 18000 2064 4565 = some (3245, 7432) :=
    run_trans' (by norm_num) (by norm_num) run_c6 h7
  have h5 : run 15000 15000 1754 3842 = some (3245, 7432) :=
    run_trans' (by norm_num) (by norm_num) run_c5 h6
  have h4 : run 18000 12000 1438 3109 = some (3245, 7432) :=
    run_trans' (by norm_num) (by norm_num) run_c4 h5
  have h3 : run 21000 9000 1117 2365 = some (3245, 7432) :=
    run_trans' (by norm_num) (by norm_num) run_c3 h4
  have h2 : run 24000 6000 783 1608 = some (3245, 7432) :=
    run_trans' (by norm_num) (by norm_num) run_c2 h3
  have h1 : run 27000 3000 430 831 = some (3245, 7432) :=
    run_trans' (by norm_num) (by norm_num) run_c1 h2
  exact run_trans' (by norm_num) (by norm_num) run_c0 h1

end A338483F


open Finset Nat

namespace A338483T

lemma semiprime_count_le (x : ℕ) (S : Finset ℕ) (hS : ∀ s ∈ S, s.Prime) :
    ∑ s ∈ S, ((Finset.Ioc s (x / s)).filter Nat.Prime).card ≤
      ((Finset.Icc 1 x).filter (fun k => (Nat.divisors k).card = 4)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun sq => sq.1 * sq.2) ?_ ?_
  · intro sq hsq
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Ioc] at hsq
    obtain ⟨hs, ⟨hsq1, hqx⟩, hq⟩ := hsq
    have hsP := hS _ hs
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
    refine ⟨⟨Nat.mul_pos hsP.pos hq.pos, ?_⟩, ?_⟩
    · calc sq.1 * sq.2 ≤ sq.1 * (x / sq.1) := Nat.mul_le_mul_left _ hqx
        _ ≤ x := Nat.mul_div_le x sq.1
    · rw [Nat.Coprime.card_divisors_mul ((Nat.coprime_primes hsP hq).mpr (by omega)),
        Nat.Prime.divisors hsP, Nat.Prime.divisors hq,
        Finset.card_insert_of_notMem (by simp; exact hsP.one_lt.ne),
        Finset.card_insert_of_notMem (by simp; exact hq.one_lt.ne)]
      simp
  · intro a ha b hb hab
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Ioc] at ha hb
    obtain ⟨has, ⟨ha1, -⟩, haq⟩ := ha
    obtain ⟨hbs, ⟨hb1, -⟩, hbq⟩ := hb
    have hP1 := hS _ has
    have hP2 := hS _ hbs
    simp only at hab
    -- the smaller prime factor is the least prime factor
    have hmin1 : Nat.minFac (a.1 * a.2) = a.1 := by
      have hne1 : a.1 * a.2 ≠ 1 := by nlinarith [hP1.two_le, haq.two_le]
      have hmp := Nat.minFac_prime hne1
      have hle : Nat.minFac (a.1 * a.2) ≤ a.1 :=
        Nat.minFac_le_of_dvd hP1.two_le (dvd_mul_right _ _)
      rcases (Nat.Prime.dvd_mul hmp).mp (Nat.minFac_dvd _) with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hmp hP1).mp h
      · have := (Nat.prime_dvd_prime_iff_eq hmp haq).mp h
        omega
    have hmin2 : Nat.minFac (b.1 * b.2) = b.1 := by
      have hne1 : b.1 * b.2 ≠ 1 := by nlinarith [hP2.two_le, hbq.two_le]
      have hmp := Nat.minFac_prime hne1
      have hle : Nat.minFac (b.1 * b.2) ≤ b.1 :=
        Nat.minFac_le_of_dvd hP2.two_le (dvd_mul_right _ _)
      rcases (Nat.Prime.dvd_mul hmp).mp (Nat.minFac_dvd _) with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hmp hP2).mp h
      · have := (Nat.prime_dvd_prime_iff_eq hmp hbq).mp h
        omega
    have h1 : a.1 = b.1 := by rw [← hmin1, ← hmin2, hab]
    have h2 : a.2 = b.2 := by
      have := hab; rw [h1] at this
      exact Nat.eq_of_mul_eq_mul_left hP2.pos this
    exact Sigma.ext h1 (heq_of_eq h2)

/-- Primes up to `b` are primes up to `a` plus primes in `(a, b]`. -/
lemma pi_le_pi_add (a b : ℕ) :
    Nat.primeCounting b ≤ Nat.primeCounting a + ((Finset.Ioc a b).filter Nat.Prime).card := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  calc ((Finset.range (b + 1)).filter Nat.Prime).card
      ≤ ((Finset.range (a + 1)).filter Nat.Prime ∪ (Finset.Ioc a b).filter Nat.Prime).card := by
        apply Finset.card_le_card
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc] at hq ⊢
        by_cases h : q ≤ a
        · exact Or.inl ⟨by omega, hq.2⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hq.2⟩
    _ ≤ _ := Finset.card_union_le _ _

/-- Upper bound for primes in `(n+1, 2n+1]` from the primorial bound. -/
lemma upper_primes (n : ℕ) :
    (((Finset.Ioc (n + 1) (2 * n + 1)).filter Nat.Prime).card : ℝ) * Real.log (n + 2) ≤
      n * Real.log 4 := by
  set T := (Finset.Ioc (n + 1) (2 * n + 1)).filter Nat.Prime with hT
  have hT' : T = Finset.filter Nat.Prime (Finset.Ico (n + 1 + 1) (n + 1 + n + 1)) := by
    rw [hT]; ext q; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, by omega⟩, h3⟩
  have hprod : ∏ p ∈ T, p ≤ 4 ^ n := by
    have h1 := primorial_add (n + 1) n
    have h2 := primorial_add_le (show n ≤ n + 1 by omega)
    rw [h1, ← hT'] at h2
    have h3 : ∏ p ∈ T, p ≤ Nat.choose (n + 1 + n) (n + 1) :=
      Nat.le_of_mul_le_mul_left h2 (primorial_pos _)
    have h4 : Nat.choose (n + 1 + n) (n + 1) = Nat.choose (2 * n + 1) n := by
      rw [show n + 1 + n = 2 * n + 1 by ring]
      rw [Nat.choose_symm_of_eq_add]; ring
    rw [h4] at h3
    exact h3.trans (Nat.choose_middle_le_pow n)
  have hpow : (n + 2) ^ T.card ≤ ∏ p ∈ T, p := by
    apply Finset.pow_card_le_prod
    intro q hq
    rw [hT] at hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    omega
  have hle : ((n + 2 : ℕ) : ℝ) ^ T.card ≤ ((4 : ℕ) : ℝ) ^ n := by
    exact_mod_cast hpow.trans hprod
  have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ T.card := by positivity
  have := Real.log_le_log hpos hle
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

/-- The central binomial coefficient is at most `(2n)^π(2n)`: each prime power dividing it is at most `2n`. -/
lemma centralBinom_le_pow_pi (n : ℕ) (hn : 1 ≤ n) :
    Nat.centralBinom n ≤ (2 * n) ^ Nat.primeCounting (2 * n) := by
  set C := Nat.centralBinom n with hC
  have hC0 : C ≠ 0 := Nat.centralBinom_ne_zero n
  have hCc : C = (2 * n).choose n := Nat.centralBinom_eq_two_mul_choose n
  have hfac : ∀ p ∈ C.factorization.support, p ^ C.factorization p ≤ 2 * n := by
    intro p _
    rw [hCc]; exact Nat.pow_factorization_choose_le (by omega)
  have hsub : C.factorization.support ⊆ (Finset.range (2 * n + 1)).filter Nat.Prime := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    have hpos : 0 < C.factorization p := Finsupp.mem_support_iff.mp hp |> Nat.pos_of_ne_zero
    have h1 := hfac p hp
    have h2 : p ≤ p ^ C.factorization p := Nat.le_self_pow (by omega) p
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hpr⟩
  calc C = C.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self hC0).symm
    _ = ∏ p ∈ C.factorization.support, p ^ C.factorization p := rfl
    _ ≤ (2 * n) ^ C.factorization.support.card := Finset.prod_le_pow_card _ _ _ hfac
    _ ≤ (2 * n) ^ ((Finset.range (2 * n + 1)).filter Nat.Prime).card :=
        Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
    _ = (2 * n) ^ Nat.primeCounting (2 * n) := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- Chebyshev-type lower bound at an even argument, from `4^m < m · C(2m, m)`. -/
lemma pi_lower_even (m : ℕ) (hm : 4 ≤ m) :
    (m : ℝ) * Real.log 4 - Real.log m ≤ (Nat.primeCounting (2 * m) : ℝ) * Real.log (2 * m) := by
  have h1 : 4 ^ m < m * Nat.centralBinom m := Nat.four_pow_lt_mul_centralBinom m hm
  have h2 : m * Nat.centralBinom m ≤ m * (2 * m) ^ Nat.primeCounting (2 * m) :=
    Nat.mul_le_mul_left _ (centralBinom_le_pow_pi m (by omega))
  have h3 : ((4 : ℕ) : ℝ) ^ m ≤ (m : ℝ) * ((2 * m : ℕ) : ℝ) ^ Nat.primeCounting (2 * m) := by
    exact_mod_cast (h1.trans_le h2).le
  have hpos4 : (0 : ℝ) < ((4 : ℕ) : ℝ) ^ m := by positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog := Real.log_le_log hpos4 h3
  rw [Real.log_mul hm0.ne' (by positivity), Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Lower bound for one `s` (weaker by `log 2` than the Chebyshev form, enough here). -/
lemma lower_pi (n s : ℕ) (hn : 15000 ≤ n) (hs : 2 ≤ s) (hs61 : s ≤ 61) :
    ((2 * n : ℝ) / s - 2) * Real.log 2 - Real.log (n + 2) ≤
      (Nat.primeCounting (2 * n / s) : ℝ) * Real.log (2 * n) := by
  set y := 2 * n / s with hy
  set m := y / 2 with hmdef
  have hys : y ≤ n := by
    rw [hy]
    calc 2 * n / s ≤ 2 * n / 2 := Nat.div_le_div_left hs (by norm_num)
      _ = n := by omega
  have hsy : 2 * n < s * (y + 1) := by
    rw [hy]
    have := Nat.lt_mul_div_succ (2 * n) (show 0 < s by omega)
    linarith
  have hy491 : 491 ≤ y := by
    by_contra h; push Not at h
    have : s * (y + 1) ≤ 61 * 491 := Nat.mul_le_mul hs61 (by omega)
    omega
  have hm4 : 4 ≤ m := by omega
  have h2m : 2 * m ≤ y := by omega
  have hy2m : y ≤ 2 * m + 1 := by omega
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hyR : (2 * n : ℝ) / s - 1 ≤ y := by
    rw [div_sub_one hspos.ne', div_le_iff₀ hspos]
    have : ((2 * n : ℕ) : ℝ) < ((s * (y + 1) : ℕ) : ℝ) := by exact_mod_cast hsy
    push_cast at this
    linarith
  have hmR : (2 * n : ℝ) / s - 2 ≤ 2 * (m : ℝ) := by
    have : (y : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hy2m
    linarith
  have hl2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev := pi_lower_even m hm4
  rw [hl2] at hev
  have hmn : (m : ℝ) ≤ n := by
    have : m ≤ n := by omega
    exact_mod_cast this
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlogm : Real.log (m : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log hm0 (by linarith)
  have hlog2m : Real.log (2 * (m : ℝ)) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hpimono : Nat.primeCounting (2 * m) ≤ Nat.primeCounting y := Nat.monotone_primeCounting h2m
  have hpiR : (Nat.primeCounting (2 * m) : ℝ) ≤ (Nat.primeCounting y : ℝ) := by exact_mod_cast hpimono
  have hlog2n0 : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by
    have : (15000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hpi0 : (0 : ℝ) ≤ (Nat.primeCounting (2 * m) : ℝ) := by positivity
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [show (Nat.primeCounting (2 * m) : ℝ) * Real.log (2 * (m : ℝ)) =
    (Nat.primeCounting (2 * m) : ℝ) * Real.log (2 * (m : ℝ)) from rfl] at hev
  have step1 : (Nat.primeCounting (2 * m) : ℝ) * Real.log (2 * (m : ℝ)) ≤
      (Nat.primeCounting (2 * m) : ℝ) * Real.log (2 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog2m hpi0
  have step2 : (Nat.primeCounting (2 * m) : ℝ) * Real.log (2 * (n : ℝ)) ≤
      (Nat.primeCounting y : ℝ) * Real.log (2 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hpiR hlog2n0
  nlinarith

/-- The set of small odd primes used on the lower side. -/
def S : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61}

lemma sum_inv_S : ∑ s ∈ S, (1 / (s : ℝ)) =
    1/3 + 1/5 + 1/7 + 1/11 + 1/13 + 1/17 + 1/19 + 1/23 + 1/29 + 1/31 + 1/37 + 1/41 + 1/43 +
      1/47 + 1/53 + 1/59 + 1/61 := by
  simp [S]
  ring

lemma card_S : S.card = 17 := by decide

lemma S_prime : ∀ s ∈ S, s.Prime := by
  intro s hs
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num

lemma S_two_le : ∀ s ∈ S, 2 ≤ s := by
  intro s hs
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
  omega

lemma two_notMem_S : (2 : ℕ) ∉ S := by decide

lemma S_le_61 : ∀ s ∈ S, s ≤ 61 := by
  intro s hs
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
  omega

end A338483T


open Finset Nat

namespace A338483T

/-- The real inequality behind the large range. -/
lemma real_core (n ℓ L l2 A B : ℝ) (hn : 15000 ≤ n)
    (hl2a : 0.6931471803 < l2) (hl2b : l2 < 0.6931471808)
    (hℓlow : 13 * l2 ≤ ℓ) (hℓup : ℓ ≤ 14 * l2 + (n + 2) / 16384 - 1)
    (hL : L ≤ l2 + ℓ) (hL0 : 0 ≤ L)
    (hB : B * ℓ ≤ 2 * n * l2)
    (hA : (2 * n * (1/3 + 1/5 + 1/7 + 1/11 + 1/13 + 1/17 + 1/19 + 1/23 + 1/29 + 1/31 + 1/37 +
        1/41 + 1/43 + 1/47 + 1/53 + 1/59 + 1/61) - 34) * l2 - 17 * ℓ ≤ A * L)
    (hAB : A ≤ B + 171) : False := by
  set σ : ℝ := 1/3 + 1/5 + 1/7 + 1/11 + 1/13 + 1/17 + 1/19 + 1/23 + 1/29 + 1/31 + 1/37 +
        1/41 + 1/43 + 1/47 + 1/53 + 1/59 + 1/61 with hσ
  have hσv' : (1.2138 : ℝ) ≤ σ := by rw [hσ]; norm_num
  clear_value σ
  have hσv : (1.2138 : ℝ) ≤ σ := hσv'
  have hℓ0 : 0 < ℓ := by linarith
  have hnl2 : 15000 * l2 + 0.6931471803 * n - 15000 * 0.6931471803 ≤ n * l2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hl2a.le)]
  have hK : 0 < 2 * n * l2 * (σ - 14/13) - 205 * l2 - 188 * ℓ := by
    nlinarith
  have s1 : ((2 * n * σ - 34) * l2 - 17 * ℓ) * ℓ ≤ A * L * ℓ :=
    mul_le_mul_of_nonneg_right hA hℓ0.le
  have s2 : A * L * ℓ ≤ (B + 171) * L * ℓ := by
    have := mul_le_mul_of_nonneg_right hAB hL0
    exact mul_le_mul_of_nonneg_right this hℓ0.le
  have s3 : (B + 171) * L * ℓ ≤ (2 * n * l2 + 171 * ℓ) * L := by
    have := mul_le_mul_of_nonneg_right hB hL0
    nlinarith
  have hpos : 0 ≤ 2 * n * l2 + 171 * ℓ := by nlinarith
  have s4 : (2 * n * l2 + 171 * ℓ) * L ≤ (2 * n * l2 + 171 * ℓ) * (l2 + ℓ) :=
    mul_le_mul_of_nonneg_left hL hpos
  have h2nl2 : 0 ≤ 2 * n * l2 / 13 := by positivity
  have hd : (2 * n * l2 + 171 * ℓ) * (l2 + ℓ) < ((2 * n * σ - 34) * l2 - 17 * ℓ) * ℓ := by
    have e : ((2 * n * σ - 34) * l2 - 17 * ℓ) * ℓ - (2 * n * l2 + 171 * ℓ) * (l2 + ℓ) =
        ℓ * (2 * n * l2 * (σ - 14/13) - 205 * l2 - 188 * ℓ) + 2 * n * l2 / 13 * (ℓ - 13 * l2) := by
      ring
    have := mul_pos hℓ0 hK
    have := mul_nonneg h2nl2 (sub_nonneg.mpr hℓlow)
    linarith
  linarith

lemma sum_lower (n ℓ : ℝ) :
    ∑ s ∈ S, ((2 * n / (s : ℝ) - 2) * Real.log 2 - ℓ) =
      (2 * n * (1/3 + 1/5 + 1/7 + 1/11 + 1/13 + 1/17 + 1/19 + 1/23 + 1/29 + 1/31 + 1/37 +
        1/41 + 1/43 + 1/47 + 1/53 + 1/59 + 1/61) - 34) * Real.log 2 - 17 * ℓ := by
  simp [S]
  ring

lemma pi_eq_count_isP (p : ℕ) :
    Nat.primeCounting p = Nat.count (fun j => A338483F.isP j = true) (p + 1) := by
  rw [Nat.primeCounting, Nat.primeCounting']
  congr 1
  funext j
  simp [A338483F.isP_iff]

lemma sum_pi_S : ∑ s ∈ S, Nat.primeCounting s = 170 := by
  rw [Finset.sum_congr rfl (fun s _ => pi_eq_count_isP s)]
  decide +kernel

lemma pi_two : Nat.primeCounting 2 = 1 := by
  rw [pi_eq_count_isP]; decide +kernel

/-- The large range of `Key`. -/
theorem key_large (p : ℕ) (hp : p.Prime) (h30 : 30000 ≤ p) :
    Nat.primeCounting p ≤ ((Finset.Ico 1 p).filter (fun k => (Nat.divisors k).card = 4)).card := by
  obtain ⟨n, rfl⟩ : ∃ n, p = 2 * n + 1 := by
    rcases hp.eq_two_or_odd' with h | ⟨n, hn⟩
    · omega
    · exact ⟨n, hn⟩
  have hn : 15000 ≤ n := by omega
  -- lower side: products `2 q` and `s q`
  have hIco : Finset.Ico 1 (2 * n + 1) = Finset.Icc 1 (2 * n) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hsemi := semiprime_count_le (2 * n) (insert 2 S) (by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | h
    · exact Nat.prime_two
    · exact S_prime s h)
  rw [Finset.sum_insert two_notMem_S, show 2 * n / 2 = n by omega] at hsemi
  rw [hIco]
  set C2 := ((Finset.Ioc 2 n).filter Nat.Prime).card
  set CS := ∑ s ∈ S, ((Finset.Ioc s (2 * n / s)).filter Nat.Prime).card with hCS
  set P' := ((Finset.Ioc (n + 1) (2 * n + 1)).filter Nat.Prime).card with hP'
  have hpn : Nat.primeCounting n ≤ 1 + C2 := by
    have := pi_le_pi_add 2 n; rw [pi_two] at this; exact this
  have hpp : Nat.primeCounting (2 * n + 1) ≤ Nat.primeCounting (n + 1) + P' := pi_le_pi_add _ _
  have hpn1 : Nat.primeCounting (n + 1) ≤ Nat.primeCounting n + 1 := by
    have h := pi_le_pi_add n (n + 1)
    have : ((Finset.Ioc n (n + 1)).filter Nat.Prime).card ≤ 1 := by
      calc _ ≤ (Finset.Ioc n (n + 1)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
    omega
  -- each `π (2n/s)` is at most `π s` plus the count in `(s, 2n/s]`
  have hsum : ∑ s ∈ S, Nat.primeCounting (2 * n / s) ≤ 170 + CS := by
    rw [← sum_pi_S, hCS, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun s _ => pi_le_pi_add s (2 * n / s))
  -- the real inequality
  have hmain : P' + 172 ≤ ∑ s ∈ S, Nat.primeCounting (2 * n / s) := by
    by_contra hcon
    push Not at hcon
    set A := ∑ s ∈ S, Nat.primeCounting (2 * n / s) with hA
    have hAB : (A : ℝ) ≤ (P' : ℝ) + 171 := by
      have : A ≤ P' + 171 := by omega
      exact_mod_cast this
    have hnR : (15000 : ℝ) ≤ n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by linarith
    have hl2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have hB := upper_primes n
    rw [hl2] at hB
    have hB' : (P' : ℝ) * Real.log ((n : ℝ) + 2) ≤ 2 * (n : ℝ) * Real.log 2 := by
      rw [hP']; linarith
    have hlowS : ∀ s ∈ S, ((2 * n : ℝ) / s - 2) * Real.log 2 - Real.log (n + 2) ≤
        (Nat.primeCounting (2 * n / s) : ℝ) * Real.log (2 * n) :=
      fun s hs => lower_pi n s hn (S_two_le s hs) (S_le_61 s hs)
    have hAL := Finset.sum_le_sum hlowS
    rw [sum_lower, ← Finset.sum_mul] at hAL
    have hAcast : (∑ s ∈ S, (Nat.primeCounting (2 * n / s) : ℝ)) = (A : ℝ) := by
      rw [hA]; push_cast; rfl
    rw [hAcast] at hAL
    have hℓlow : 13 * Real.log 2 ≤ Real.log ((n : ℝ) + 2) := by
      have e13 : Real.log ((2 : ℝ) ^ 13) = 13 * Real.log 2 := by
        rw [Real.log_pow]; norm_num
      rw [← e13]
      apply Real.log_le_log (by norm_num)
      linarith
    have hℓup : Real.log ((n : ℝ) + 2) ≤ 14 * Real.log 2 + ((n : ℝ) + 2) / 16384 - 1 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 2) / 16384 by positivity)
      rw [Real.log_div (by positivity) (by norm_num),
        show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow] at h1
      push_cast at h1
      linarith
    have hL : Real.log (2 * (n : ℝ)) ≤ Real.log 2 + Real.log ((n : ℝ) + 2) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      have : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith
    have hL0 : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
    exact real_core n (Real.log ((n : ℝ) + 2)) (Real.log (2 * (n : ℝ))) (Real.log 2) A P'
      hnR Real.log_two_gt_d9 Real.log_two_lt_d9 hℓlow hℓup hL hL0 hB' hAL hAB
  omega

end A338483T


namespace A338483

/-- `Key` for every prime `p ≥ 37`: kernel scan below 30000, Chebyshev bounds from 30000 on. -/
theorem key : Key := by
  intro p hp h37
  show Nat.primeCounting p ≤ ((Finset.Ico 1 p).filter (fun k => (Nat.divisors k).card = 4)).card
  rcases Nat.lt_or_ge p 30000 with h | h
  · exact A338483F.key_of_run 30000 _ _ A338483F.run_30000 p h hp h37
  · exact A338483T.key_large p hp h

/-- Negation of `oeis_338483_conjecture_0`, with no hypotheses. -/
theorem disproof : ¬ ∃ n : ℕ, n > 0 ∧ Nat.Prime (a n) ∧ a n > 31 := disproof_of_key key

end A338483

end
