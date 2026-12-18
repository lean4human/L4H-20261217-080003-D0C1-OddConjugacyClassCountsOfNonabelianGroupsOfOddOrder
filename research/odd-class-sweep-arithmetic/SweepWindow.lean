import SweepReconstruction

namespace SweepResidue

/-- Check an ordered list of inclusive intervals against a half-open window.
Each interval used by the checker must contain the first integer still uncovered. -/
def windowCovered (first stop : ℤ) : List (ℤ × ℤ) → Bool
  | [] => decide (stop ≤ first)
  | (lo, hi) :: rest =>
      if stop ≤ first then true
      else decide (lo ≤ first ∧ first ≤ hi) && windowCovered (hi + 1) stop rest

theorem windowCovered_sound {first stop : ℤ} {intervals : List (ℤ × ℤ)}
    (checked : windowCovered first stop intervals = true)
    {v : ℤ} (hfirst : first ≤ v) (hstop : v < stop) :
    ∃ interval ∈ intervals, interval.1 ≤ v ∧ v ≤ interval.2 := by
  induction intervals generalizing first with
  | nil =>
    have h := of_decide_eq_true checked
    omega
  | cons interval rest ih =>
    obtain ⟨lo, hi⟩ := interval
    have active : ¬ stop ≤ first := by omega
    simp only [windowCovered, active, ite_false, Bool.and_eq_true, decide_eq_true_eq] at checked
    by_cases covered : v ≤ hi
    · exact ⟨(lo, hi), List.mem_cons_self, checked.1.1.trans hfirst, covered⟩
    · obtain ⟨interval, hm, hlo, hhi⟩ := ih checked.2 (by omega)
      exact ⟨interval, List.mem_cons_of_mem _ hm, hlo, hhi⟩

/-- Soundness of the residue window step composed with box reconstruction.
Each listed interval carries the arithmetic hypotheses for one class-count formula. -/
theorem reconstruct_of_covered_windows
    {T z l h t : ℤ}
    (positive : 0 < T) (oddT : T % 2 = 1) (evenZ : z % 2 = 0)
    (oddTgt : t % 2 = 1) (reachesLow : T * l + z ≤ t)
    (reachesHigh : t ≤ T * (h - 48) + z)
    (windows : ℤ → List (ℤ × ℤ))
    (coverage : ∀ e, l ≤ e → e < h → e % 6 = 1 →
      windowCovered 0 (3 * T) (windows e) = true)
    (arithmetic : ∀ e, l ≤ e → e < h → e % 6 = 1 → ∀ interval ∈ windows e,
      ∃ r s M₁ M₂ start offset : ℤ,
        0 < r ∧ 0 < s ∧ IsCoprime r s ∧ s ≤ M₁ + 1 ∧ r ≤ M₂ + 1 ∧
        T * e + z - start = 16 * offset ∧
        offset - r * M₁ - s * M₂ + s * r ≤ interval.1 ∧ interval.2 ≤ offset - s * r) :
    ∃ e : ℤ, l ≤ e ∧ e < h ∧ e % 6 = 1 ∧
      ∃ interval ∈ windows e, ∃ r s M₁ M₂ start i j : ℤ,
        0 ≤ i ∧ i ≤ M₁ ∧ 0 ≤ j ∧ j ≤ M₂ ∧
        t = start + 16 * (r * i + s * j) := by
  obtain ⟨e, v, heLo, heHi, heMod, hvLo, hvHi, heq⟩ :=
    exists_offset_in_window positive oddT evenZ oddTgt reachesLow reachesHigh
  obtain ⟨interval, hin, hlo, hhi⟩ :=
    windowCovered_sound (coverage e heLo heHi heMod) hvLo hvHi
  obtain ⟨r, s, M₁, M₂, start, offset, hr, hs, coprime, wide, tall, hstep, lo, hi⟩ :=
    arithmetic e heLo heHi heMod interval hin
  obtain ⟨i, j, hiLo, hiHi, hjLo, hjHi, reconstructed⟩ :=
    coordinates_of_offset hr hs coprime wide tall hstep (lo.trans hlo) (hhi.trans hi)
  refine ⟨e, heLo, heHi, heMod, interval, hin, r, s, M₁, M₂, start, i, j,
    hiLo, hiHi, hjLo, hjHi, ?_⟩
  linarith only [heq, reconstructed]

end SweepResidue

#print axioms SweepResidue.windowCovered_sound
#print axioms SweepResidue.reconstruct_of_covered_windows
