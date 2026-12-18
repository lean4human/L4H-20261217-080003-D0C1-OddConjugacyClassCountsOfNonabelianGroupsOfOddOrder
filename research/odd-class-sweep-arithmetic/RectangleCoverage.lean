import Mathlib

/-- The rectangle-to-interval step in Section 5 of Sohaib Ali's FIELD.md. -/
theorem bounded_linear_combination {r s a b x : ℤ}
    (rPos : 0 < r) (sPos : 0 < s) (coprime : IsCoprime r s)
    (wide : s ≤ a + 1) (tall : r ≤ b + 1)
    (lower : (r - 1) * (s - 1) ≤ x)
    (upper : x ≤ r*a + s*b - (r - 1) * (s - 1)) :
    ∃ i j : ℤ, 0 ≤ i ∧ i ≤ a ∧ 0 ≤ j ∧ j ≤ b ∧ x = r*i + s*j := by
  obtain ⟨c, d, bezout⟩ := coprime
  let i₀ := (c*x) % s
  let j₀ := d*x + r*((c*x)/s)
  have iNonneg : 0 ≤ i₀ := Int.emod_nonneg _ sPos.ne'
  have iLt : i₀ < s := Int.emod_lt_of_pos _ sPos
  have iBound : i₀ ≤ s - 1 := by omega
  have expansion : c*x = i₀ + s*((c*x)/s) := by
    dsimp [i₀]
    linarith [Int.emod_add_mul_ediv (c*x) s]
  have firstRep : x = r*i₀ + s*j₀ := by
    dsimp [j₀]
    linear_combination -x * bezout + r * expansion
  have jNonneg : 0 ≤ j₀ := by
    by_contra! neg
    have le : j₀ ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left iBound rPos.le,
      mul_le_mul_of_nonneg_left le sPos.le]
  by_cases within : j₀ ≤ b
  · exact ⟨i₀, j₀, iNonneg, by omega, jNonneg, within, firstRep⟩
  let shift := (j₀ - b - 1) / r + 1
  let i := i₀ + s*shift
  let j := j₀ - r*shift
  have shiftPositive : 0 ≤ shift := by
    dsimp [shift]
    have nonneg : 0 ≤ (j₀ - b - 1) / r := Int.ediv_nonneg (by omega) rPos.le
    omega
  have hi : 0 ≤ i := add_nonneg iNonneg (mul_nonneg sPos.le shiftPositive)
  have shiftEq : j = b + 1 - r + (j₀ - b - 1) % r := by
    dsimp [j, shift]
    have remainder := Int.emod_add_mul_ediv (j₀-b-1) r
    linear_combination -remainder
  have jLow : b + 1 - r ≤ j := by
    rw [shiftEq]
    have := Int.emod_nonneg (j₀-b-1) rPos.ne'
    omega
  have jHigh : j ≤ b := by
    rw [shiftEq]
    have := Int.emod_lt_of_pos (j₀-b-1) rPos
    omega
  have finalRep : x = r*i + s*j := by
    dsimp [i,j]
    linear_combination firstRep
  have iHigh : i ≤ a := by
    by_contra! large
    have large' : a + 1 ≤ i := by omega
    nlinarith [mul_le_mul_of_nonneg_left large' rPos.le,
      mul_le_mul_of_nonneg_left jLow sPos.le]
  exact ⟨i, j, hi, iHigh, by omega, jHigh, finalRep⟩

#print axioms bounded_linear_combination
