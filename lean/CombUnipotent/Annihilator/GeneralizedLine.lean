import CombUnipotent.Annihilator.GeneralizedTwo
import CombUnipotent.Annihilator.CorootUnique
import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.Algebra.Lie.Weights.Linear

/-! # Nonzero generalized adjoint weights lie on their root lines -/

namespace BMSZ.Counting.Continuation.AV.Flag

open LieAlgebra LieModule
attribute [local instance] BMSZ.Counting.Continuation.AV.Flag.cartan

variable {D : LieData} {B : Flag D} {α : B.Weight} {x e f : D.L}

theorem in_generalized (hx : B.HasRoot α x) : x ∈ rootSpace B.h (⇑α) := by
  apply weightSpace_le_genWeightSpace
  exact (mem_weightSpace _ _).mpr hx.2

theorem generalized_line {H : B.h} (he : B.HasRoot α e) (hf : B.HasRoot (-α) f)
    (t : IsSl2Triple H.val e f) (ht : α H = 2) (hx : x ∈ rootSpace B.h (⇑α)) :
    ∃ c : ℂ, x = c • e := by
  have hy : ⁅f,x⁆ ∈ B.h := by
    have hf' := in_generalized hf
    rw [show (⇑(-α) : B.h → ℂ) = -(⇑α : B.h → ℂ) from rfl] at hf'
    have h := lie_mem_genWeightSpace_of_mem_genWeightSpace hf' hx
    rw [neg_add_cancel] at h
    change ⁅f,x⁆ ∈ rootSpace B.h 0 at h
    rwa [rootSpace_zero_eq] at h
  let Y : B.h := ⟨⁅f,x⁆,hy⟩
  let c : ℂ := -α Y / 2
  have hs : x - c • e ∈ rootSpace B.h (⇑α) :=
    (rootSpace B.h (⇑α)).sub_mem hx ((rootSpace B.h (⇑α)).smul_mem c (in_generalized he))
  obtain ⟨n,hn⟩ := (mem_genWeightSpace _ _ _).mp hs H
  rw [ht] at hn
  have hfx : ⁅e,⁅f,x⁆⁆ = (-α Y) • e := by
    change ⁅e,Y.val⁆ = (-α Y) • e
    rw [← lie_skew, he.2, neg_smul]
  have hfe : ⁅e,⁅f,e⁆⁆ = (2 : ℂ) • e := by
    rw [← lie_skew f e, t.lie_e_f, lie_neg, ← lie_skew e H.val, neg_neg, he.2 H, ht]
  refine ⟨c,sub_eq_zero.mp (D.generalized_two t n hn ?_)⟩
  rw [lie_sub,lie_smul,lie_sub,lie_smul,hfx,hfe,smul_smul,
    show c * 2 = -α Y by unfold c; ring,sub_self]

end BMSZ.Counting.Continuation.AV.Flag
