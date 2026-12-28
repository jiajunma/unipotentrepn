import CombUnipotent.Theory.MixedBoundPrime

/-! # A maximal left annihilator in a prime quotient -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical

variable {R : Type} [Ring R] {I J K : TwoSidedIdeal R}


def kernel (I : TwoSidedIdeal R) (x : R) : Ideal R :=
  Submodule.comap (LinearMap.mulRight R x) I.asIdeal

theorem mem_kernel {x r : R} : r ∈ kernel I x ↔ r*x ∈ I := Iff.rfl

theorem Prime.step [IsNoetherianRing R] (h : Prime I) (L : Ideal R) (hn : ¬L ≤ I.asIdeal) :
    ∃ y ∈ L, y ∉ I ∧ ∀ r : R, r*y*y ∈ I → r*y ∈ I := by
  let S := {M : Ideal R | ∃ x ∈ L, x ∉ I ∧ M = kernel I x}
  have hw : WellFounded (fun J I : Ideal R ↦ I < J) := wellFounded_gt
  obtain ⟨x,hx,hi⟩ := not_le_iff_exists_mem_notMem.mp hn
  obtain ⟨M,⟨a,ha,h₀,rfl⟩,hm⟩ := hw.has_min S ⟨_,x,hx,hi,rfl⟩
  obtain ⟨b,hb⟩ := h.sandwich h₀ h₀
  have hm' : kernel I (a*b*a) ≤ kernel I a := by
    by_contra hv
    refine hm _ ⟨a*b*a,L.smul_mem (a*b) ha,hb,rfl⟩ ⟨?_,hv⟩
    intro x h
    rw [mem_kernel,← mul_assoc,← mul_assoc]
    exact I.mul_mem_right _ _ (I.mul_mem_right _ _ (mem_kernel.mp h))
  refine ⟨b*a,L.smul_mem _ ha,?_,?_⟩
  · intro e
    exact hb (by rw [mul_assoc]; exact I.mul_mem_left _ _ e)
  intro r hr
  rw [← mul_assoc]
  apply mem_kernel.mp
  apply hm'
  simpa only [mem_kernel,mul_assoc] using hr

end BMSZ.Theory.MixedBound
