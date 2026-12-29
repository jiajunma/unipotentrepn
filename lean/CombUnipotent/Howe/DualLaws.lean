import CombUnipotent.Howe.DualStrict

/-!
# The contravariant maps on smooth duals
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary MeasureTheory QuotientDual
open scoped Classical
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

namespace Contragredient

variable {A : ClassicalGroup} {d : A.CoverData} {X Y U V : Action A.G}
  {J : Pairing X.V U.V} {B : Pairing Y.V V.V}
  (a : Contragredient d (operators X) (operators U) J)
  (b : Contragredient d (operators Y) (operators V) B)
  (f : X.V →L[ℂ] Y.V) (hf : X.Intertwines Y f)

theorem transpose_open (h : Function.Injective f) : IsOpenMap (a.transpose b f hf) := by
  let : UniformSpace U.V := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace V.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup U.V := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup V.V := isUniformAddGroup_of_addCommGroup
  have := a.right.complete
  have := a.right.poly
  have := a.right.count
  have := b.right.complete
  have := b.right.poly
  have := b.right.count
  have := OpenCell.frechet_baire U.V
  exact OpenCell.open_of_surjective _ (a.transpose_onto b f hf h)

theorem transpose_id :
    a.transpose a (ContinuousLinearMap.id ℂ _) (fun _ _ ↦ rfl) = ContinuousLinearMap.id ℂ _ :=
  (transpose_unique _ _ _ _ _ fun _ _ ↦ rfl).symm

theorem transpose_comp {Z W : Action A.G} {C : Pairing Z.V W.V}
    (c : Contragredient d (operators Z) (operators W) C) (g : Y.V →L[ℂ] Z.V)
    (hg : Y.Intertwines Z g) (h : X.Intertwines Z (g.comp f)) :
    a.transpose c (g.comp f) h = (a.transpose b f hf).comp (b.transpose c g hg) := by
  symm
  apply transpose_unique
  intro x w
  rw [ContinuousLinearMap.comp_apply,transpose_pair,transpose_pair,ContinuousLinearMap.comp_apply]

theorem transpose_add (g : X.V →L[ℂ] Y.V) (hg : X.Intertwines Y g)
    (h : X.Intertwines Y (f+g)) :
    a.transpose b (f+g) h = a.transpose b f hf + a.transpose b g hg := by
  symm
  apply transpose_unique
  intro x v
  change J x (a.transpose b f hf v + a.transpose b g hg v) = B (f x + g x) v
  rw [map_add,transpose_pair,transpose_pair,map_add,LinearMap.add_apply]

theorem transpose_smul (z : ℂ) (h : X.Intertwines Y (z • f)) :
    a.transpose b (z • f) h = z • a.transpose b f hf := by
  symm
  apply transpose_unique
  intro x v
  change J x (z • a.transpose b f hf v) = B (z • f x) v
  rw [map_smul,transpose_pair,map_smul,LinearMap.smul_apply]

end Contragredient
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
