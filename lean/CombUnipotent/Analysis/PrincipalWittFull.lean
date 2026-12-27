import CombUnipotent.Analysis.PrincipalWittEmbedded

/-! # Every doubled extension with the same restricted vacuum -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real MeasureTheory Heisenberg QuaternionicBoundary BMSZ.Analysis.Positive.Rallis

variable {J : Type*} [TopologicalSpace J] {W : Oscillator (Sp × Ostar) 8}
  (D : Frames (J := J) W) (hv : Vacuum.Spherical W.vacuum)
  {L K : Type*} [Group L] [TopologicalSpace L] [TopologicalSpace K] [CompactSpace K]
  {Ξ : Coord 2 → ℝ} (hΞ : HC (2/2) 4 5 Ξ)
  {Ω : Oscillator (L × Sp) 16} (R : L → Coord 2) (he : R 1 = 0)
  (ι : Ostar → L) (hr : ∀ y, R (ι y) = embedded y)
  (P : Oscillator.CartanFrames K Ω 2 0 0 (R ∘ Prod.fst) (spCoord.coord ∘ Prod.snd))

include D hv hΞ he hr P in
theorem reverse_full
    (hW : ∀ y g, Ω.vacuum (ι y,g) = W.vacuum (g,y) * W.vacuum (g,1)) :
    ∃ (p q : Seminorm ℂ (CompletedTensor ℂ (Model 16))) (c : ℝ)
      (I : MatrixIntegral ds trivialCoeff (fun g ↦ Ω.coeff (1,g)) p q c), 0 < c ∧
      let X := {η : ℝ | Nonempty (ReducedBound I.form
        (fun d ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ ℂ) (Ω.move.left d)) R 2 η Ξ)}
      IsGreatest X (-3) ∧ ¬ ∃ (μ η a : ℝ) (M : Coord 1 → ℝ), -4 < μ + η ∧ 0 ≤ a ∧
        IsBounded 2 μ (orth.xi (dk .orthogonal)) M ∧ (∀ y, 1 ≤ a * M (orthCoord.coord y)) ∧
        η ∈ X := by
  refine opposite_sharp_value (J := K) spCoord orthCoord (sp.scale_pos _ _) (orth.scale_pos _ _)
    (sp.inner_meas _ _) (orth.outer_meas _ _) spHC orthHC R he hΞ ι hr Ω.move ?_ ?_
    (Vacuum.vector 16) (Vacuum.vector 16) ?_
  · convert P.chart using 1
  · exact fun u v ↦ ((Ω.coeff_continuous u v).comp
      (continuous_const.prodMk continuous_id)).measurable
  · rintro ⟨g,y⟩
    refine ⟨_,_,hv.cartanValue D.value (g,y),?_,hW y g⟩
    simpa only [Function.comp_apply,orth_zero] using hv.cartanValue D.value (g,1)

end BMSZ.Analysis.Principal.Model.QMat
