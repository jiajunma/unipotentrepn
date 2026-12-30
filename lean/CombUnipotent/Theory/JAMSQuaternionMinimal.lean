import CombUnipotent.Theory.JAMSQuaternionPeak

/-! # Exclusion of the minimal dual parameter for the quaternionic group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate

theorem no_quaternion_minimal {m : ℕ} (hm : 0 < m) {X : Action (QuaternionGL m)} (h : SpecialA
    quaternionMatrix [m+m-1,1] X) :
    False := by
  letI : Nontrivial X.V := h.2.1.1
  obtain ⟨d, hcw, hd, hk⟩ := h.2.2
  letI : PolynormableSpace ℂ X.V := hcw.1
  letI : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  obtain ⟨K, v, L, hL, hp, paths⟩ := quaternion_common_peak (X := X) hcw.2.2.2.1
  let E := fun i j ↦ d (generator i j)
  let P := compactP (exchange m) polarity E
  let Q := compactQ (exchange m) polarity E
  have hP (i j : Fin (m + m)) : (L (P i j (P i j v))).re ≤ 0 := by
    have ht := quaternion_velocity_peak hd v L hp (paths i j).1
    simp only [quaternion_image_p] at ht
    exact ht
  have hQ (i j : Fin (m + m)) : (L (Q i j (Q i j v))).re ≤ 0 := by
    have ht := quaternion_velocity_peak hd v L hp (paths i j).2
    simp only [quaternion_image_q] at ht
    exact ht
  have h₁ := compact_pair_peak_sum P Q v L hP hQ
  have h₂ := compact_pair_scalar_value P Q v L _ (quaternion_special_sum hm hk) hL
  exact (not_lt_of_ge (le_trans (le_of_eq h₂.symm) h₁)) (minimal_scalar_positive hm)

end BMSZ.Theory.Paper.JAMS
