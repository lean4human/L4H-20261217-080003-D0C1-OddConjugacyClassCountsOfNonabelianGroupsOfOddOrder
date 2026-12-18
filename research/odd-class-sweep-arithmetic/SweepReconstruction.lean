import RectangleCoverage
import SweepResidue

namespace SweepResidue

/-- The offset used by the sweep equals the difference between the center
and the initial class count, in units of sixteen. -/
theorem offset_identity (A B S a b e f u c : ℤ)
    (hc : 2 * c = A - B - 16 * (a - b)) :
    let T := A - 16 * S
    let z := 8 * (B - 16 * S)
    let shifted := e + 48 * u
    let r := shifted + 8
    let s := r - 8 * f
    let offset := (a - S) * shifted + 8 * (b - S) - 3 * u * T + (f - 1) * c
    T * e + z - (s * (A - 16 * a) + 8 * f * (B - 16 * b)) = 16 * offset := by
  dsimp only
  linear_combination -8 * (f - 1) * hc

/-- Every integer accepted by the sweep's interval condition determines
coordinates in the full digit rectangle. -/
theorem coordinates_of_offset {r s M₁ M₂ center start offset v : ℤ}
    (hr : 0 < r) (hs : 0 < s) (hcoprime : IsCoprime r s)
    (hwide : s ≤ M₁ + 1) (htall : r ≤ M₂ + 1)
    (heq : center - start = 16 * offset)
    (hlo : offset - r * M₁ - s * M₂ + s * r ≤ v)
    (hhi : v ≤ offset - s * r) :
    ∃ i j : ℤ, 0 ≤ i ∧ i ≤ M₁ ∧ 0 ≤ j ∧ j ≤ M₂ ∧
      center - 16 * v = start + 16 * (r * i + s * j) := by
  have margin : (r - 1) * (s - 1) ≤ r * s := by nlinarith
  have lower : (r - 1) * (s - 1) ≤ offset - v := by nlinarith
  have upper : offset - v ≤ r * M₁ + s * M₂ - (r - 1) * (s - 1) := by
    nlinarith
  obtain ⟨i, j, hi₀, hi₁, hj₀, hj₁, hij⟩ :=
    bounded_linear_combination hr hs hcoprime hwide htall lower upper
  exact ⟨i, j, hi₀, hi₁, hj₀, hj₁, by linarith⟩

end SweepResidue

#print axioms SweepResidue.offset_identity
#print axioms SweepResidue.coordinates_of_offset
