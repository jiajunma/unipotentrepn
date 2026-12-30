import CombUnipotent.Theory.SectionReflection
import CombUnipotent.Theory.SectionPiece

/-! # The two determinant cases and their actual chart map -/

namespace BMSZ.Howe.SmoothTower.Restriction
open BMSZ.Analysis (Kind)
open BMSZ.Orbit BMSZ.Theory BMSZ.Theory.Orthogonal BMSZ.Construction
open BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical

/-- Lift a real reflection in type B or nonempty type D. -/
theorem orthogonal_odd {S : Stage} (h : S.sig.kind = .B ∨ S.sig.kind = .D ∧ S.rows ≠ []) :
  ∃ g : S.G, (FinalTwist.determinant S).val g = -1 := by
  have ht : twists S.rows S.sig.kind = 2 := by
    unfold twists
    exact if_pos h
  obtain ⟨g, hg⟩ := SmoothInduction.residual_reflection (S := S) ht
  exact ⟨g, hg⟩

/-- The determinant kernel of an empty D stage is the entire covering group. -/
theorem empty_D_full {S : Stage} (hd : S.sig.kind = .D) (he : S.rows = []) :
  Function.Surjective (SpecialGroup S).subtype := by
  intro g
  have hdim : S.sig.dim = 0 := by
    have h := S.dimension
    rw [hd, show Kind.D.shift = 0 by rfl, add_zero, he, List.sum_nil] at h
    exact_mod_cast h
  have hfin : Module.finrank ℂ S.V = 0 := by
    rw [← S.space.gradingSignature_sum, S.native.matched.signature]
    change S.sig.dim = 0
    exact hdim
  refine ⟨⟨g, ?_⟩, rfl⟩
  change LinearMap.det (S.native.defining.data.rep g).val.toLinearMap = 1
  exact LinearMap.det_eq_one_of_finrank_eq_zero hfin _

/-- Transport the determinant kernel to the exact group coordinates of the tower. -/
theorem specialMap_range {T : Tower} {C : Charts T} {S : Stage} {s : Kind} {z : Signs}
    (u : Position C S s z) :
  (specialMap u).range =
      ((FinalTwist.determinant S).val.comp u.group.symm.toMonoidHom).ker := by
  ext g
  constructor
  · rintro ⟨h, rfl⟩
    change (FinalTwist.determinant S).val (u.group.symm (u.group h.val)) = 1
    rw [u.group.symm_apply_apply]
    exact h.property
  · intro hg
    refine ⟨⟨u.group.symm g, hg⟩, ?_⟩
    exact u.group.apply_symm_apply g

end BMSZ.Howe.SmoothTower.Restriction
