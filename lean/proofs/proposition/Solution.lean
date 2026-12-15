import Target

open Polynomial Finset
open scoped BigOperators

private theorem choose_shift_prime (p m r : ℕ) [Fact p.Prime] :
    ((m + p).choose r : ZMod p) =
      (m.choose r : ZMod p) + if p ≤ r then (m.choose (r - p) : ZMod p) else 0 := by
  rw [← coeff_one_add_X_pow, pow_add, add_pow_char (1 : (ZMod p)[X]) X p,
    one_pow, mul_add, mul_one, coeff_add, coeff_mul_X_pow']
  split <;> simp [coeff_one_add_X_pow, *]

private theorem choose_second_difference (p m r : ℕ) [Fact p.Prime] (hr : r < 2 * p) :
    ((m + p + p).choose r : ZMod p) + (m.choose r : ZMod p) =
      2 * ((m + p).choose r : ZMod p) := by
  have h0 := choose_shift_prime p m r
  have h1 := choose_shift_prime p (m + p) r
  by_cases hpr : p ≤ r
  · have hp : ¬ p ≤ r - p := by omega
    have hh := choose_shift_prime p m (r - p)
    simp only [ite_eq_left hpr, ite_eq_right hp, add_zero] at h0 h1 hh
    linear_combination h1 + (1 : ZMod p) * hh - h0
  · simp only [ite_eq_right hpr, add_zero] at h0 h1
    linear_combination h1 - h0

private theorem choose_shift_four (m r : ℕ) (hr : r < 4) :
    ((m + 4).choose r : ZMod 2) = (m.choose r : ZMod 2) := by
  have hfour : ((1 : (ZMod 2)[X]) + X)^4 = 1 + X^4 := by
    simpa using (add_pow_char_pow (1 : (ZMod 2)[X]) X 2 2)
  rw [← coeff_one_add_X_pow, pow_add, hfour, mul_add, mul_one, coeff_add, coeff_mul_X_pow']
  simp [coeff_one_add_X_pow, not_le.mpr hr]

private def rookPart (R : Type*) [Semiring R] (n j : ℕ) : R :=
  ((n + j).choose (2 * j) : R) + ((n + j - 1).choose (2 * j) : R)

private theorem rookPart_zero (R : Type*) [Semiring R] {n j : ℕ} (h : n < j) :
    rookPart R n j = 0 := by
  unfold rookPart
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  simp

private theorem rook_second_difference (p n j : ℕ) [Fact p.Prime] (hn : 0 < n) (hj : j < p) :
    rookPart (ZMod p) (n + p + p) j + rookPart (ZMod p) n j =
      2 * rookPart (ZMod p) (n + p) j := by
  have h₁ := choose_second_difference p (n + j) (2 * j) (by omega)
  have h₂ := choose_second_difference p (n + j - 1) (2 * j) (by omega)
  unfold rookPart
  rw [show n + p + p + j - 1 = n + j - 1 + p + p by omega,
    show n + p + p + j = n + j + p + p by omega,
    show n + p + j - 1 = n + j - 1 + p by omega,
    show n + p + j = n + j + p by omega]
  linear_combination h₁ + h₂

private theorem rook_shift_four (n j : ℕ) (hn : 0 < n) (hj : j < 2) :
    rookPart (ZMod 2) (n + 4) j = rookPart (ZMod 2) n j := by
  unfold rookPart
  rw [show n + 4 + j - 1 = n + j - 1 + 4 by omega,
    show n + 4 + j = n + j + 4 by omega,
    choose_shift_four _ _ (by omega), choose_shift_four _ _ (by omega)]

private def unsignedTerm (R : Type*) [Semiring R] (n j : ℕ) : R :=
  rookPart R n j * (j.factorial : R) * ((n - j).choose 3 : R)

private theorem unsigned_second_difference (p n j : ℕ) [Fact p.Prime]
    (hp : 3 < p) (hn : 0 < n) (hj : j < p) :
    unsignedTerm (ZMod p) (n + p + p) j + unsignedTerm (ZMod p) n j =
      2 * unsignedTerm (ZMod p) (n + p) j := by
  have hrook := rook_second_difference p n j hn hj
  have hthird : ¬ p ≤ 3 := by omega
  have hc2 : ((n + p + p - j).choose 3 : ZMod p) =
      ((n + p - j).choose 3 : ZMod p) := by
    simpa [ite_eq_right hthird, show n + p - j + p = n + p + p - j by omega] using
      choose_shift_prime p (n + p - j) 3
  unfold unsignedTerm
  rw [hc2]
  by_cases h : j ≤ n
  · have hc1 : ((n + p - j).choose 3 : ZMod p) = ((n - j).choose 3 : ZMod p) := by
      simpa [ite_eq_right hthird, show n - j + p = n + p - j by omega] using
        choose_shift_prime p (n - j) 3
    rw [hc1]
    linear_combination (j.factorial : ZMod p) * ((n - j).choose 3 : ZMod p) * hrook
  · rw [rookPart_zero (ZMod p) (by omega : n < j)] at hrook ⊢
    simp only [zero_mul, add_zero] at hrook ⊢
    linear_combination (j.factorial : ZMod p) * ((n + p - j).choose 3 : ZMod p) * hrook

private theorem unsigned_shift_four (n j : ℕ) (hn : 0 < n) (hj : j < 2) :
    unsignedTerm (ZMod 2) (n + 4) j = unsignedTerm (ZMod 2) n j := by
  have hc : ((n + 4 - j).choose 3 : ZMod 2) = ((n - j).choose 3 : ZMod 2) := by
    simpa [show n - j + 4 = n + 4 - j by omega] using
      choose_shift_four (n - j) 3 (by decide)
  unfold unsignedTerm
  rw [rook_shift_four n j hn hj, hc]

private def signedTerm (R : Type*) [Ring R] (n j : ℕ) : R :=
  (-1 : R) ^ (n + j + 1) * unsignedTerm R n j

private def signedSum (R : Type*) [Ring R] (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1), signedTerm R n j

private theorem signedSum_truncate (n p : ℕ) (hp : 0 < p) :
    signedSum (ZMod p) n = ∑ j ∈ Finset.range p, signedTerm (ZMod p) n j := by
  unfold signedSum
  by_cases h : p ≤ n + 1
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro j _ hj
    have hjp : p ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
    have hf : (j.factorial : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial hp hjp)
    simp [signedTerm, unsignedTerm, hf]
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have hjn : n < j := by simp only [Finset.mem_range, not_lt] at hj; omega
    simp [signedTerm, unsignedTerm, rookPart_zero (ZMod p) hjn]

private theorem signedSum_mod (n p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (hn : 0 < n) :
    signedSum (ZMod p) n + 2 * signedSum (ZMod p) (n + p) +
      signedSum (ZMod p) (n + p + p) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  simp only [signedSum_truncate _ _ hp.pos, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j hj
  have hjp := Finset.mem_range.mp hj
  by_cases hp2 : p = 2
  · subst p
    have h2 : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl _)
    have hsign : (-1 : ZMod 2) = 1 := neg_eq_iff_add_eq_zero.mpr (by simpa only [one_add_one_eq_two] using h2)
    have hs := unsigned_shift_four n j hn hjp
    rw [show n + 2 + 2 = n + 4 by omega]
    simp [h2, signedTerm, hsign, hs, ← two_mul]
  · have hpge := hp.two_le
    have hm := unsigned_second_difference p n j (by omega : 3 < p) hn hjp
    have hsign := (hp.odd_of_ne_two hp2).neg_one_pow (α := ZMod p)
    unfold signedTerm
    rw [show n + p + p + j + 1 = (n + j + 1) + p + p by omega,
      show n + p + j + 1 = (n + j + 1) + p by omega]
    simp only [pow_add, hsign]
    linear_combination ((-1 : ZMod p) ^ (n + j + 1)) * hm

private noncomputable def sourceHit (n : ℕ) : Polynomial ℚ :=
  if n = 0 then 1
  else
    Finset.sum (Finset.range (n + 1)) fun k =>
      Polynomial.C
        (((2 * n : ℕ) : ℚ) / ((2 * n - k : ℕ) : ℚ) *
          (Nat.choose (2 * n - k) k : ℚ) * (Nat.factorial (n - k) : ℚ)) *
        (Polynomial.X - 1) ^ k

private theorem rook_eq (n j : ℕ) (hn : 0 < n) (hj : j ≤ n) :
    rookPart ℚ n j =
      (((2 * n : ℕ) : ℚ) / ((n + j : ℕ) : ℚ)) * ((n + j).choose (n - j) : ℚ) := by
  have ht : 0 < n + j := by omega
  have hsmall : 2 * j ≤ n + j := by omega
  have hs : (n + j).choose (n - j) = (n + j).choose (2 * j) := by
    rw [← Nat.choose_symm hsmall, show n + j - 2 * j = n - j by omega]
  rw [hs]
  have h := Nat.choose_mul_succ_eq (n + j - 1) (2 * j)
  rw [show n + j - 1 + 1 = n + j by omega,
    show n + j - 2 * j = n - j by omega] at h
  have hq : ((n + j - 1).choose (2 * j) : ℚ) * (n + j : ℕ) =
      ((n + j).choose (2 * j) : ℚ) * (n - j : ℕ) := by exact_mod_cast h
  have hsum : ((n + j : ℕ) : ℚ) + (n - j : ℕ) = (2 * n : ℕ) := by
    exact_mod_cast (show n + j + (n - j) = 2 * n by omega)
  have hne : ((n + j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold rookPart
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hne).mpr
  -- The sum of the two binomial coefficients removes the denominator.
  linear_combination hq + ((n + j).choose (2 * j) : ℚ) * hsum

private theorem sourceHit_coeff (n : ℕ) (hn : 0 < n) :
    (sourceHit n).coeff 3 = signedSum ℚ n := by
  unfold sourceHit signedSum
  rw [ite_eq_right hn.ne']
  simp only [finsetSum_coeff, coeff_C_mul]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  rw [show n + 1 - 1 - j = n - j by omega,
    show 2 * n - (n - j) = n + j by omega,
    show n - (n - j) = j by omega, ← rook_eq n j hn hjn]
  rw [sub_eq_add_neg, ← C_1, ← C_neg, coeff_X_add_C_pow]
  unfold signedTerm unsignedTerm
  by_cases h : 3 ≤ n - j
  · have hs : (-1 : ℚ) ^ (n - j - 3) = (-1) ^ (n + j + 1) := by
      rw [neg_one_pow_eq_pow_mod_two (R := ℚ) (n - j - 3),
        neg_one_pow_eq_pow_mod_two (R := ℚ) (n + j + 1)]
      congr 1
      omega
    rw [hs]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n - j < 3)]
    simp

private theorem cast_signedSum {R : Type*} [Ring R] (n : ℕ) :
    (signedSum ℤ n : R) = signedSum R n := by
  simp [signedSum, signedTerm, unsignedTerm, rookPart]

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ n p : ℕ, 3 ≤ n → Nat.Prime p → p ≠ 3 →
    ∃ q : ℤ, (sourceHit n).coeff 3 + 2 * (sourceHit (n + p)).coeff 3 +
      (sourceHit (n + 2 * p)).coeff 3 = (p : ℚ) * (q : ℚ)
  intro n p hn hp hp3
  rw [show n + 2 * p = n + p + p by omega]
  rw [sourceHit_coeff n (by omega), sourceHit_coeff (n + p) (by omega),
    sourceHit_coeff (n + p + p) (by omega)]
  let s := signedSum ℤ n + 2 * signedSum ℤ (n + p) + signedSum ℤ (n + p + p)
  have hz : (s : ZMod p) = 0 := by
    simpa only [s, Int.cast_add, Int.cast_mul, Int.cast_ofNat, cast_signedSum] using
      signedSum_mod n p hp hp3 (by omega)
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp hz
  refine ⟨q, ?_⟩
  have hcast := congrArg (fun x : ℤ => (x : ℚ)) hq
  simpa only [s, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, cast_signedSum]
    using hcast
