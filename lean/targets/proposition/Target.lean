import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Ring.Parity
import Mathlib.SetTheory.Cardinal.Finite

def wishpool_target_prop : Prop :=
  ∀ t : ℕ, t > 3 → Odd t →
    ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = t