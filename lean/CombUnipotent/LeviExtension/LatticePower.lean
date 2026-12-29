import CombUnipotent.LeviExtension.LatticePieces

/-! # One exponent from the descending chain condition on the smaller fibre -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

namespace ParameterLattice

variable (L : ParameterLattice M)

theorem zero_depth (h : L.Pieces) (hl : L.auxiliary.FiniteLength) :
    ∃ n, (L.depth n).val = ⊥ := by
  obtain ⟨_,⟨n,rfl⟩,hmin⟩ := hl.dcc.has_min _ (Set.range_nonempty L.depth)
  refine ⟨n,eq_bot_iff.mpr ?_⟩
  intro w hw
  apply L.separates h w
  intro k
  rcases le_total k n with hk | hk
  · exact L.depth_antitone hk hw
  · have e := (L.depth_antitone hk).eq_or_lt.resolve_right
      (hmin _ (Set.mem_range_self k))
    rw [e]
    exact hw

theorem cancel_power {n m : ℕ} (e : (L.depth n).val = ⊥) (hm : n ≤ m + 1)
    (x : X) (hx : (L.z ^ (m+1)) x ∈ L.A) : (L.z ^ m) x ∈ L.A := by
  let a : L.A := ⟨_,hx⟩
  have ha : L.restricted.range.mkQ a ∈ (L.depth n).val :=
    L.depth_antitone hm (L.depth_of_mem _ a x rfl)
  rw [e,Submodule.mem_bot] at ha
  obtain ⟨b,hb⟩ := (L.in_auxiliary_kernel a).mp ha
  change L.z b.val = (L.z ^ (m+1)) x at hb
  rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply] at hb
  exact L.regular hb ▸ b.prop

theorem bound_at_depth {n : ℕ} (e : (L.depth n).val = ⊥)
    (x : X) (m : ℕ) (hx : (L.z ^ m) x ∈ L.A) : (L.z ^ (n-1)) x ∈ L.A := by
  induction m with
  | zero => exact L.clear_mono (Nat.zero_le (n-1)) hx
  | succ m ih =>
    rcases le_or_gt n (m+1) with hm | hm
    · exact ih (L.cancel_power e hm x hx)
    · exact L.clear_mono (show m + 1 ≤ n - 1 by omega) hx

theorem bounded_of_length (h : L.Pieces) (hl : L.auxiliary.FiniteLength) :
    ∃ n : ℕ, ∀ x, (L.z ^ n) x ∈ L.A := by
  obtain ⟨n,e⟩ := L.zero_depth h hl
  refine ⟨n-1,fun x ↦ ?_⟩
  obtain ⟨m,hx⟩ := L.pointwise h x
  exact L.bound_at_depth e x m hx

end ParameterLattice
end BMSZ.Theory.LeviExtension
