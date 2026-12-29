import CombUnipotent.Analysis.ThetaCartanAxes
import CombUnipotent.Analysis.ThetaSmallWords
import CombUnipotent.Theory.GoodIntegralGeneratedCompact

/-! # Ordered compact coordinates on the given classical cover -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Theta

open BMSZ.Analysis.SectionTen.Moment QuotientDual HarishChandra StarExact.Decay
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open BMSZ.Analysis.Polar.Lie BMSZ.Analysis.OpenCell.Compact
open scoped Classical Matrix.Norms.Operator

variable {S : ClassicalGroup} (d : S.CoverData) (A : CartanAxes S.space S.sig)

def compactLine (i : CompactIndex S.space) (t : ℝ) : S.native.K :=
  ⟨motion d (toTangent S (A.a i)) t,in_compact d (A.a i) (A.fixed i) t⟩

theorem line_direction (i : CompactIndex S.space) : Direction (compactLine d A i) := by
  have h := direction d (toTangent S (A.a i))
  exact ⟨h.cont.subtype_mk _,Subtype.ext h.zero,fun s t ↦ Subtype.ext (h.add s t)⟩

def compactMatrices (S : ClassicalGroup) : Submodule ℝ (Mat S.V) :=
  (compactReal S.space).map (matrices S.space).toLinearMap

def compactAxis (i : CompactIndex S.space) : compactMatrices S :=
  ⟨matrices S.space (A.a i).val,_,⟨(A.a i).prop,A.fixed i⟩,rfl⟩

def compactCoordinate (i : CompactIndex S.space) : compactMatrices S →L[ℝ] ℝ :=
  (((hs S.space S.sig (A.a i).val).comp
    (matrices S.space).symm.toLinearMap).comp (compactMatrices S).subtype).toContinuousLinearMap

theorem compact_coordinates (x : compactMatrices S) :
    ∑ i, compactCoordinate A i x • compactAxis A i = x := by
  apply (compactMatrices S).subtype_injective
  obtain ⟨Y,hy,he⟩ := x.prop
  change matrices S.space Y = x.val at he
  have h (i) : compactCoordinate A i x = hs S.space S.sig (A.a i).val Y := by
    change hs S.space S.sig _ ((matrices S.space).symm x.val) = _
    rw [← he,AlgEquiv.symm_apply_apply]
  simp only [map_sum,map_smul,Submodule.subtype_apply,h,compactAxis]
  conv_rhs => rw [← he,← A.compact Y hy]
  simp only [map_sum,map_smul]

theorem compact_matrix_continuous (S : ClassicalGroup) :
    Continuous (S.native.represent.comp S.native.K.subtype) :=
  ((mat_cont S.matrix S.native.native).comp S.native.cover.cont).comp continuous_subtypeVal

theorem compact_words : SmallWords (compactLine d A) := by
  apply small_words (S.native.represent.comp S.native.K.subtype) (compactMatrices S)
    (compactLine d A) (compactAxis A) (compactCoordinate A) (compact_matrix_continuous S)
    _ _ (line_direction d A) _ (compact_coordinates A)
  · refine (d.finite.preimage (Subtype.val_injective (p := fun g ↦ g ∈ S.native.K)).injOn).subset ?_
    intro k hk
    change S.native.cover.proj k.val = 1
    apply mat_injective S.matrix
    rw [map_one]
    exact hk
  · intro k
    let u : S.matrix.compact := ⟨S.native.cover.proj k.val,k.prop⟩
    refine ⟨_,⟨difference S.matrix u.val,compact_difference S.matrix u⟩,?_⟩
    change matrices S.space (op S.matrix u.val - op S.matrix u.val⁻¹) = _
    rw [map_sub]
    unfold u
    simp only [← map_inv]
    rfl
  · intro i t
    exact (lifts d (toTangent S (A.a i))).choose_spec.2 t

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Theta
