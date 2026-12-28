import CombUnipotent.Theory.GoodIntegralVectorProbe

/-! # One set of indices for the original and conjugate seminorms -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace Directional.VectorGraph

theorem reindex {H E W F G K I J : Type} [Group G] [Group H] [TopologicalSpace H]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
    [TopologicalSpace K] {ρ : G → E →L[ℂ] E}
    {M : Induction.Model H H F W 1 ρ} {ps : I → Probe M K}
    (h : Profile.CompactOpen M ps) {p : J → I} (hp : Function.Surjective p) :
    Profile.CompactOpen M (fun j ↦ ps (p j)) := by
  obtain ⟨q,hq,he⟩ := h
  refine ⟨fun j ↦ q (p j),?_,fun j ↦ he (p j)⟩
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hq ⊢
  exact hq.trans (hp.iInf_comp (fun i ↦ Filter.comap (⇑(q i)) (𝓝 0))).symm

abbrev Index {H : Type} (D : Set (ℝ → H)) (E : Type)
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :=
  List ↥D × ℕ × Projective.Index E

def zeroIndex {H : Type} (D : Set (ℝ → H)) (E : Type)
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] : Index D E :=
  ⟨[],0,⟨0,continuous_const⟩⟩

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
