import CombUnipotent.Howe.DualExact

/-!
# Uniqueness of the prescribed smooth dual and invariance of the order

Transpose the identity in the two directions. Both composites are
the identity by nondegeneracy. The source is unchanged, so the
transport respects the matrix coefficient at every group element.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary MeasureTheory QuotientDual
open scoped Classical
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

namespace Contragredient

variable {A : ClassicalGroup} {d : A.CoverData} {X U V : Action A.G}
  {J : Pairing X.V U.V} {B : Pairing X.V V.V}
  (a : Contragredient d (operators X) (operators U) J)
  (b : Contragredient d (operators X) (operators V) B)

def changeDual := b.transpose a (ContinuousLinearMap.id ℂ _) (fun _ _ ↦ rfl)

theorem changeDual_pair (x : X.V) (u : U.V) : B x (a.changeDual b u) = J x u :=
  b.transpose_pair a _ (fun _ _ ↦ rfl) x u

theorem changeDual_inverse (u : U.V) : b.changeDual a (a.changeDual b u) = u :=
  dual_separates (fun x ↦ (b.changeDual_pair a x _).trans (a.changeDual_pair b x u)) a

def dualEquiv : U.V ≃L[ℂ] V.V where
  toFun := a.changeDual b
  invFun := b.changeDual a
  left_inv := a.changeDual_inverse b
  right_inv := b.changeDual_inverse a
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := (a.changeDual b).continuous
  continuous_invFun := (b.changeDual a).continuous

theorem dualEquiv_intertwines : U.Intertwines V (a.dualEquiv b).toContinuousLinearMap :=
  b.transpose_intertwines a (ContinuousLinearMap.id ℂ _) (fun _ _ ↦ rfl)

def comparison :
    PairedEquiv (operators X) (operators U) J (operators X) (operators V) B :=
  ⟨ContinuousLinearEquiv.refl ℂ _,a.dualEquiv b,a.changeDual_pair b,
    fun _ _ ↦ rfl,a.dualEquiv_intertwines b⟩

include a b in
theorem exists_unique :
    ∃! i : U.V ≃L[ℂ] V.V, (∀ x u, B x (i u) = J x u) ∧ U.Intertwines V i.toContinuousLinearMap := by
  refine ⟨a.dualEquiv b,⟨a.changeDual_pair b,a.dualEquiv_intertwines b⟩,fun i hi ↦ ?_⟩
  ext u
  exact dual_separates (fun x ↦ (hi.1 x u).trans (a.changeDual_pair b x u).symm) b

include a b in
theorem order_iff (μ : ℝ) :
    Bounded A.native.geometry A.sig.kind.mult μ A.native.profile (operators X) J ↔
    Bounded A.native.geometry A.sig.kind.mult μ A.native.profile (operators X) B :=
  ⟨(b.comparison a).pull_bound,(a.comparison b).pull_bound⟩

end Contragredient
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
