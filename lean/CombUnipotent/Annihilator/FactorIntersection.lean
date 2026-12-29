import CombUnipotent.Annihilator.SimpleCyclic
import CombUnipotent.Cartans.RealParameterComposition

/-! # Survival of a simple layer modulo a stable subspace
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall BMSZ.Theory.Annihilator
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {M N : Fibre R} {U V W : Submodule ℂ M.V}

theorem factor_intersection (f : Factor M N U V) (hs : N.Simple)
    (hw : ∀ b, ∀ w ∈ W, M.d b w ∈ W) {r : R} (hr : ∀ x ∈ U, M.d r x ∈ W)
    (hne : ¬ ∀ x ∈ V, M.d r x ∈ W) :
  ∀ x ∈ V, x ∈ W → x ∈ U := by
  intro x hx hxW
  by_contra hxU
  let v : V := ⟨x, hx⟩
  have hv : f.q v ≠ 0 := by
    intro h
    exact hxU ((f.kernel v).mp h)
  apply hne
  intro y hy
  obtain ⟨b, hb⟩ :=
    StringOperator.simple_cyclic N.d hs.2 _ hv (f.q ⟨y, hy⟩)
  have hu : y - M.d b x ∈ U := by
    apply (f.kernel ((⟨y, hy⟩ : V) - ⟨_, f.stable b v⟩)).mp
    rw [map_sub, sub_eq_zero]
    exact hb.symm.trans (f.action b v).symm
  have hsub := hr _ hu
  rw [map_sub] at hsub
  have hadd := W.add_mem hsub (hw r _ (hw b x hxW))
  rwa [sub_add_cancel] at hadd

theorem factor_contains (f : Factor M N U V)
    (hi : ∀ x ∈ V, x ∈ W → x ∈ U) (J : TwoSidedIdeal R)
    (hj : ∀ a ∈ J, ∀ y, M.d a y ∈ W) : J ≤ N.ann := by
  intro a ha
  refine mem.mpr fun x ↦ ?_
  obtain ⟨v, rfl⟩ := f.surj x
  rw [← f.action]
  exact (f.kernel _).mpr (hi _ (f.stable a v) (hj a ha _))

end BMSZ.Counting.Continuation.AV.Composition
