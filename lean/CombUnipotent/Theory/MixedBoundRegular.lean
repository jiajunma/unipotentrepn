import CombUnipotent.Theory.MixedBoundSum

/-! # A right multiplier inducing an injection on the prime quotient -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical

variable {R : Type} [Ring R] {I J K : TwoSidedIdeal R}


theorem Prime.regular [IsNoetherianRing R] (h : Prime I) (hJ : I < J) :
    ∃ x ∈ J, ∀ r, r*x ∈ I → r ∈ I := by
  let S := {W : Ideal R | ∃ x ∈ J, FreeImage I W x}
  have hw : WellFounded (fun J I : Ideal R ↦ I < J) := wellFounded_gt
  obtain ⟨W,⟨x,hx,hW⟩,hm⟩ := hw.has_min S
    ⟨I.asIdeal,0,J.zero_mem,I.zero_mem,fun _ e _ ↦ e⟩
  refine ⟨x,hx,?_⟩
  by_contra! hn
  obtain ⟨r,hr,hi⟩ := hn
  obtain ⟨a,ha,h₀⟩ := not_le_iff_exists_mem_notMem.mp hJ.not_ge
  obtain ⟨b,hb⟩ := h.sandwich h₀ hi
  have hL : ¬J.asIdeal ⊓ kernel I x ≤ I.asIdeal := by
    intro ht
    refine hb (ht ⟨J.mul_mem_right _ _ (J.mul_mem_right _ _ ha),?_⟩)
    change a*b*r*x ∈ I
    rw [mul_assoc _ r]
    exact I.mul_mem_left _ _ hr
  obtain ⟨y,⟨hy,hk⟩,hn,hs⟩ := h.step _ hL
  obtain ⟨W',hw',hf⟩ := hW.grow (mem_kernel.mp hk) hn hs
  exact hm W' ⟨_,J.add_mem hx hy,hf⟩ hw'

end BMSZ.Theory.MixedBound
