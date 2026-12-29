import CombUnipotent.Annihilator.PairLift

/-! # The simultaneous action of the enveloping algebra and the full compact group
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D}

/-- A common operator algebra for pairs. Its action remembers each operator
separately, including compact elements outside the identity component. -/
abbrev RealSetting.PairAlgebra (S : RealSetting F) := FreeAlgebra ℂ (D.U ⊕ S.K.G)

namespace HCModule
variable {S : RealSetting F} (X : HCModule S)

/-- The two actions on the original vector space, extended by the universal
property. No new representations of the real group are introduced. -/
def joint : Fibre S.PairAlgebra where
  V := X.M.V
  d := FreeAlgebra.lift ℂ (Sum.elim X.M.d X.action)

theorem joint_left (a : D.U) :
    X.joint.d (FreeAlgebra.ι ℂ (Sum.inl a)) = X.M.d a :=
  FreeAlgebra.lift_ι_apply (Sum.elim X.M.d X.action) _

theorem joint_right (k : S.K.G) :
    X.joint.d (FreeAlgebra.ι ℂ (Sum.inr k)) = X.action k :=
  FreeAlgebra.lift_ι_apply (Sum.elim X.M.d X.action) _

theorem joint_stable (U : Submodule ℂ X.M.V) :
    (∀ a, ∀ v ∈ U, X.joint.d a v ∈ U) ↔
      (∀ a, ∀ v ∈ U, X.M.d a v ∈ U) ∧ (∀ k, ∀ v ∈ U, X.action k v ∈ U) := by
  constructor
  · intro h
    constructor
    · intro a
      rw [← X.joint_left a]
      exact h _
    · intro k
      rw [← X.joint_right k]
      exact h _
  · rintro ⟨hu, hk⟩
    apply stable_lift (Sum.elim X.M.d X.action) U
    rintro (a|k)
    · exact hu a
    · exact hk k

theorem joint_simple : X.joint.Simple ↔ X.Simple := by
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun U hu hk ↦ h U ((X.joint_stable U).mpr ⟨hu, hk⟩)⟩
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun U hu ↦ ?_⟩
    obtain ⟨ha, hk⟩ := (X.joint_stable U).mp hu
    exact h U ha hk

theorem joint_equivalent (Y : HCModule S) :
    AV.Equivalent X.joint Y.joint ↔ X.Equivalent Y := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, ?_, ?_⟩
    · intro a v
      rw [← X.joint_left a, ← Y.joint_left a]
      exact he _ _
    · intro k v
      rw [← X.joint_right k, ← Y.joint_right k]
      exact he _ _
  · rintro ⟨e, ha, hk⟩
    refine ⟨e, map_lift (Sum.elim X.M.d X.action) (Sum.elim Y.M.d Y.action) e.toLinearMap ?_⟩
    rintro (a|k)
    · exact ha a
    · exact hk k

end HCModule

end BMSZ.Counting.Continuation.AV
