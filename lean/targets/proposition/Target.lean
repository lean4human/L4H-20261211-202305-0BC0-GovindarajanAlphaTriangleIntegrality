import Mathlib

def wishpool_target_prop : Prop :=
  let idealCount (r m : ℕ) : ℕ :=
    Nat.card {D : Finset (Multiset (Fin r)) //
      D.card = m ∧
        ∀ x ∈ D, 2 ≤ x.card ∧ ∀ y ≤ x, 2 ≤ y.card → y ∈ D}
  ∃ rows : ℕ → Polynomial ℚ,
    (∀ m r : ℕ, (rows m).eval (r : ℚ) =
      2 ^ m * (m.factorial : ℚ) * (idealCount r m : ℚ)) ∧
    (∀ m : ℕ, (rows m).natDegree ≤ 2 * m) ∧
    ∀ m z : ℕ, ∃ a : ℤ,
      (if z ≤ 2 * m then (rows m).coeff (2 * m - z) else 0) = (a : ℚ)
