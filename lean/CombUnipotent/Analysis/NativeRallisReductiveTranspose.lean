import CombUnipotent.Analysis.NativeRallisReductiveCasimir

/-! # The Casimir is symmetric for the contragredient pairing -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E}
  {H : Type} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  {σ : G →* (H →L[ℂ] H)} {B : Pairing E H} {U : Fin n → H →L[ℂ] H}

theorem generator_adjoint (a : QuotientDual.Paired (⇑π) (⇑σ) B)
    (hd : ∀ i, Generates π (M.chart.d i) (D i)) (hu : ∀ i, Generates σ (M.chart.d i) (U i))
    (i : Fin n) (x : E) (y : H) :
    B x (U i y) = - B (D i x) y := by
  let L : E →L[ℂ] ℂ := ⟨B.flip y,a.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let F : H →L[ℂ] ℂ := ⟨B x,a.continuous.comp (continuous_const.prodMk continuous_id)⟩
  apply contrary_derivatives (test_zero hd i x L) (test_zero hu i y F)
  intro t
  have he := M.path_inverse (c.a i) t
  rw [M.path_axis] at he
  rw [← he]
  exact a.adjoint _ x y

theorem casimir_adjoint (a : QuotientDual.Paired (⇑π) (⇑σ) B)
    (hd : ∀ i, Generates π (M.chart.d i) (D i)) (hu : ∀ i, Generates σ (M.chart.d i) (U i))
    (x : E) (y : H) :
    B x (casimir c U y) = B (casimir c D x) y := by
  rw [casimir_apply,casimir_apply,map_sub,map_sub,LinearMap.sub_apply,compactSquare,compactSquare]
  exact congrArg₂ (· - ·)
    (transpose_squares (ι := c.KAxis) B (fun i ↦ D i.val) (fun i ↦ U i.val)
      (fun i ↦ generator_adjoint a hd hu i.val) x y)
    (transpose_squares (ι := c.PAxis) B (fun i ↦ D i.val) (fun i ↦ U i.val)
      (fun i ↦ generator_adjoint a hd hu i.val) x y)

end BMSZ.Analysis.OpenCell.Reductive
