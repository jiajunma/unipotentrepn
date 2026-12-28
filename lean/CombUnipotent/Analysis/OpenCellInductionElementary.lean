import CombUnipotent.Analysis.OpenCellInductionTest

/-! # Continuous elementary translates in the open orbit model -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology

variable {G H E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H H F W χ ρ}
  {Z : Type} {X I : Type*} [TopologicalSpace X] [CompactSpace X]

variable [IsUniformAddGroup E] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace H] [IsTopologicalGroup H] {ι : G →* H}

theorem Model.elementary_orbits (J : I → MatrixTest M X Z)
    (ht : WithSeminorms fun i ↦ (J i).test)
    (hb : ∀ i, Continuous (J i).base)
    (ha : ∀ g y, M.a g y = ι g⁻¹ * y) (hi : Continuous ι)
    (hv : ∀ f, Continuous (M.value f)) (hχ : Continuous χ)
    (hρ : ∀ x, Continuous fun g ↦ ρ g x) : M.PureContinuous := by
  intro x y
  apply MatrixTest.continuous J ht
  intro i
  simp only [(J i).matched.commute,(J i).matched.pure,M.elementary_eval,ha]
  exact ((hχ.comp continuous_fst).mul ((hv _).comp
    ((hi.comp continuous_fst.inv).mul ((hb i).comp continuous_snd)))).smul
      ((hρ x).comp continuous_fst)

end BMSZ.Analysis.OpenCell.Induction
