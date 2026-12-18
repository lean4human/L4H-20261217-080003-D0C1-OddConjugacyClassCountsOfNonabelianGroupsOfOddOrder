import Mathlib

namespace SweepResidue

private theorem eight_dvd_square_sub_one {a : ℤ} (ha : a % 2 = 1) :
    8 ∣ a * a - 1 := by
  have hnonneg : 0 ≤ a % 8 := Int.emod_nonneg _ (by decide)
  have hlt : a % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  have hodd : (a % 8) % 2 = 1 := by omega
  apply Int.dvd_of_emod_eq_zero
  rw [Int.sub_emod, Int.mul_emod]
  interval_cases h : a % 8 <;> norm_num at *

/-- The modular reduction in Section 1 of Sohaib Ali's SWEEP.md. An odd
target in the advertised interval can be checked in one offset window. -/
theorem exists_offset_in_window {T z l h t : ℤ}
    (hT : 0 < T) (hT_odd : T % 2 = 1) (hz_even : z % 2 = 0)
    (ht_odd : t % 2 = 1)
    (hl : T * l + z ≤ t) (hu : t ≤ T * (h - 48) + z) :
    ∃ e v : ℤ, l ≤ e ∧ e < h ∧ e % 6 = 1 ∧ 0 ≤ v ∧ v < 3 * T ∧
      T * e + z - t = 16 * v := by
  let d := (t - T - z) / 2
  have hd : t - T - z = 2 * d := by
    dsimp [d]
    omega
  obtain ⟨r, hr⟩ := eight_dvd_square_sub_one (a := 3 * T) (by omega)
  let e₀ := 1 + 6 * ((3 * T) * d)
  have h₀ : T * e₀ + z - t = 16 * (r * d) := by
    calc
      T * e₀ + z - t = 2 * d * ((3 * T) * (3 * T) - 1) := by
        dsimp [e₀]
        linear_combination -hd
      _ = 16 * (r * d) := by rw [hr]; ring
  let turns := (T * e₀ + z - t) / (48 * T)
  let e := e₀ - 48 * turns
  let v := r * d - 3 * T * turns
  have hmod : T * e + z - t = (T * e₀ + z - t) % (48 * T) := by
    have he := Int.emod_add_mul_ediv (T * e₀ + z - t) (48 * T)
    dsimp [e, turns]
    linear_combination -he
  have hsum : T * e + z - t = 16 * v := by
    dsimp [e, v]
    linear_combination h₀
  have hpos : 0 < 48 * T := by omega
  have hnonneg : 0 ≤ T * e + z - t := hmod ▸ Int.emod_nonneg _ hpos.ne'
  have hupper : T * e + z - t < 48 * T := hmod ▸ Int.emod_lt_of_pos _ hpos
  have hle : l ≤ e := by
    by_contra! hlt
    linarith [mul_lt_mul_of_pos_left hlt hT]
  have hlt : e < h := by
    by_contra! hle'
    have hmul := mul_le_mul_of_nonneg_left hle' hT.le
    linarith [show T * (h - 48) = T * h - 48 * T by ring]
  refine ⟨e, v, hle, hlt, ?_, by omega, by omega, hsum⟩
  dsimp [e, e₀]
  omega

end SweepResidue
