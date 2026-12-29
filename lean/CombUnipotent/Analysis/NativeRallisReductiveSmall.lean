import CombUnipotent.Analysis.NativeRallisReductiveDualNorm
import CombUnipotent.Analysis.NativeRallisReductivePlacement
import CombUnipotent.Analysis.NativeRallisReductiveTopology
import CombUnipotent.Analysis.NativeRallisSourceFullTopology
import CombUnipotent.Analysis.NativeRallisSourceRiesz
import CombUnipotent.Analysis.OpenCellClosureModel

/-! # The common compact realization of a paired source -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open ClassicalGroup.RallisRange.SourceNorms
open BMSZ.Analysis.Positive MeasureTheory StarExact
open Closure
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)}
  [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace K]
  [LocallyCompactSpace G] [FiniteDimensional ℝ R]
  {H : Type} [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [T2Space H] [FirstCountableTopology H] [CompleteSpace H]
  {σ : G →* (H →L[ℂ] H)}
  {B : Pairing E H}

attribute [local instance] countable right inv

theorem small_model (a : PairedCW d π σ B) :
    ∃ (Q : Type) (_ : NormedAddCommGroup Q) (_ : InnerProductSpace ℂ Q)
      (j : E →L[ℂ] Q) (v : H →L⋆[ℂ] Q),
      Small (dk K) K.subtype (⇑σ) (⇑π) B.flip {g | Direction g} {g | Direction g} j v := by
  obtain ⟨D,hD⟩ := a.left.generators
  obtain ⟨U,hU⟩ := a.right.generators
  obtain ⟨Q,n,i,cq,j,hj,hr,h,hT,p,hp,he⟩ := placement a hD
  obtain ⟨v,hv⟩ := riesz_pair hj hr hp he
  have hi := dual_injective hv a.pairing.right
  have hE (x) (hx : normA j x = 0) : x = 0 :=
    hj ((norm_eq_zero.mp (show ‖j x‖ = 0 from hx)).trans (map_zero j).symm)
  have hH (y) (hy : normD v y = 0) : y = 0 :=
    hi ((norm_eq_zero.mp (show ‖v y‖ = 0 from hy)).trans (map_zero v).symm)
  have hg := dual_cost hv hr a.pairing h
  have hK : Continuous K.subtype := continuous_subtypeVal
  refine ⟨Q,n,i,j,v,flip_pair a.pairing,metric_pair hv hr h,?_,?_,
    a.left.weak_on,fun _ h ↦ Direction.map _ hK h,
    fun _ h ↦ Direction.inverse (Direction.map _ hK h),
    fun x ↦ (a.left.strong x).comp hK,fun x ↦ (a.left.strong x).comp hK.inv,
    fun x ↦ by rw [map_one,inv_one,map_one]; rfl,a.right.admissible,
    Kernels.separates_compact K⟩
  · obtain ⟨r,hr₀,hb⟩ := hT
    exact compact_topology a.right hU (hg.controlled v.continuous.norm)
      (normD_form v) hH hg ⟨r,hr₀,dual_casimir hv hr hD hU a.pairing hr₀ hb⟩
  exact full_topology hK (compact_topology a.left hD (h.controlled j.continuous.norm)
    (normA_form j) hE h hT)

end BMSZ.Analysis.OpenCell.Reductive
