import CombUnipotent.Analysis.NativeRallisReductiveData
import CombUnipotent.Analysis.NativeRallisLength
import CombUnipotent.Analysis.PositivePeterSeparation
import CombUnipotent.Analysis.IntegralTenSchur
import CombUnipotent.Analysis.SphericalRootsUnimodular

/-! # Admissibility, finite vectors and the two chain conditions -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep QuotientDual StarExact.Decay
open Symplectic.RadialGrowth Compact MeasureTheory Filter Topology
open scoped Classical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

abbrev dk (K : Subgroup G) [CompactSpace K] : Measure K := Measure.haar

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem countable (K : Subgroup G) : SecondCountableTopology K :=
  Topology.IsInducing.secondCountableTopology
    (show Topology.IsInducing ((↑) : K → G) from .subtypeVal)

attribute [local instance] countable

theorem right (K : Subgroup G) [CompactSpace K] : (dk K).IsMulRightInvariant :=
  compact_right _

attribute [local instance] right

theorem inv (K : Subgroup G) [CompactSpace K] : (dk K).IsInvInvariant :=
  Positive.ClassicalRoots.inversion _

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} [CompactSpace K] {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)}

theorem CW.admissible (a : CW d π) : Admissible (dk K) K.subtype (⇑π) := by
  obtain ⟨D,h⟩ := a.length
  have hl := h.countable.irreducible (by rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance)
  exact InductionStep.admissible (by rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance)
    (fun x ↦ (a.strong x).comp continuous_subtypeVal.inv) hl

theorem CW.compact_dense (a : CW d π) : Dense (finiteSpace K.subtype π : Set E) := by
  have hs (x : E) : Continuous fun k ↦ π (K.subtype k)⁻¹ x :=
    (a.strong x).comp continuous_subtypeVal.inv
  exact finite_dense hs (accepts_compact (dk := dk K) (i := fun k ↦ (K.subtype k)⁻¹) hs)

theorem CW.chains (a : CW d π) :
    ACC π ∧ WellFounded ((· < ·) : Invariant π → _ → Prop) := by
  obtain ⟨D,h⟩ := a.length
  have hs (x : E) : Continuous fun k ↦ π (K.subtype k)⁻¹ x :=
    (a.strong x).comp continuous_subtypeVal.inv
  have ha := accepts_compact (dk := dk K) (i := fun k ↦ (K.subtype k)⁻¹) hs
  have hm : StrictMono h.part := by
    intro S T hst
    refine lt_of_le_not_ge (show S.val ⊓ _ ≤ T.val ⊓ _ from inf_le_inf_right _ hst.le) ?_
    intro he
    apply hst.not_ge
    apply closed_span hs (Kernels.separates_compact K) ha T S
    exact fun x hx hfin ↦ (show x ∈ (h.part S).val from he
      (show x ∈ (h.part T).val from ⟨hx,hfin⟩)).1
  exact ⟨(InvImage.wf h.part h.acc).mono (fun _ _ hlt ↦ hm hlt),
    (InvImage.wf h.part h.dcc).mono (fun _ _ hlt ↦ hm hlt)⟩

end BMSZ.Analysis.OpenCell.Reductive
