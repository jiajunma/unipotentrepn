import CombUnipotent.Analysis.OpenCellInductionMeasured
import CombUnipotent.Analysis.OpenCellGeometryKernelTests

/-! # Continuity on elementary orbits from the actual matrix tests -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology

variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H Y F W χ ρ}
  {Z : Type} {X I : Type*} [TopologicalSpace X] [CompactSpace X]

theorem MatrixTest.compact_control (J : MatrixTest M X Z) {A : Type*} [TopologicalSpace A]
    {f : A → W} (h : Continuous fun z : A × X ↦ M.fib.ev (J.base z.2) (J.R (f z.1))) :
    Continuous fun a ↦ J.test (f a) := by
  have hb : BddAbove (Set.range fun x ↦
      J.p.comp ((M.fib.ev (J.base x)).comp J.R).toLinearMap) := by
    rw [Seminorm.bddAbove_range_iff]
    intro w
    exact (isCompact_range (J.hp.comp (J.ev (J.R w)))).bddAbove
  have hc := isCompact_univ.continuous_sSup
    (f := fun a x ↦ J.p (M.fib.ev (J.base x) (J.R (f a)))) (J.hp.comp h)
  simp only [Set.image_univ] at hc
  simp only [MatrixTest.test,Seminorm.iSup_apply hb]
  exact hc

theorem MatrixTest.continuous [IsUniformAddGroup E] (J : I → MatrixTest M X Z)
    (ht : WithSeminorms fun i ↦ (J i).test)
    {A : Type*} [TopologicalSpace A] {f : A → W}
    (h : ∀ i, Continuous fun z : A × X ↦ M.fib.ev ((J i).base z.2) ((J i).R (f z.1))) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun a ↦ (ht.tendsto_nhds _ _).mpr ?_
  intro i ε hε
  have e : Continuous fun z : A × X ↦
      M.fib.ev ((J i).base z.2) ((J i).R (f z.1 - f a)) := by
    simp only [map_sub]
    exact (h i).sub (((J i).ev ((J i).R (f a))).comp continuous_snd)
  exact (((J i).compact_control (f := fun b ↦ f b - f a) e).continuousAt
    (x := a)).eventually (gt_mem_nhds (by simpa using hε))

end BMSZ.Analysis.OpenCell.Induction
