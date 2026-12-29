import CombUnipotent.CountingProof.BlockFrame
import CombUnipotent.CountingProof.BlockVolume
import CombUnipotent.CountingProof.BlockOrder

/-! # The wedge of the given block volumes in the original standard space
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit.Orientation
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

theorem joint_wedge {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {m n : ℕ} (a c : Basis (Fin m) ℂ V) (b d : Basis (Fin n) ℂ W)
    (ha : a.det c = 1) (hb : b.det d = 1)
    (e : (V × W) →ₗ[ℂ] U) (F : U [⋀^Fin (m+n)]→ₗ[ℂ] ℂ) :
  F (e ∘ Standard.jointBasis c d) = F (e ∘ Standard.jointBasis a b) := by
  have h := (wedge_iff (Standard.jointBasis a b) (Standard.jointBasis c d)).mpr (by
    rw [joint_det a b c d, ha, hb, one_mul])
  exact h (F.compLinearMap e)

end BMSZ.Counting.DualGroup
