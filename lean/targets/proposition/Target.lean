import Mathlib

def wishpool_target_prop : Prop :=
  let hitPolynomial : ℕ → Polynomial ℚ := fun m =>
    if m = 0 then 1
    else
      Finset.sum (Finset.range (m + 1)) fun k =>
        Polynomial.C
          (((2 * m : ℕ) : ℚ) / ((2 * m - k : ℕ) : ℚ) *
            (Nat.choose (2 * m - k) k : ℚ) * (Nat.factorial (m - k) : ℚ)) *
          (Polynomial.X - 1) ^ k
  let a : ℕ → ℚ := fun m => (hitPolynomial m).coeff 3
  ∀ n p : ℕ, 3 ≤ n → Nat.Prime p → p ≠ 3 →
    ∃ q : ℤ, a n + 2 * a (n + p) + a (n + 2 * p) = (p : ℚ) * (q : ℚ)
