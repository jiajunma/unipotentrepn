import CombUnipotent.Cartans.RealMatrixSpCarries

/-! # Real normalizers on the original space realize exactly the admissible permutations -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

open Module.End Regular Change
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {N : Subgroup (W ≃ₗ[ℂ] W)}

variable [Fintype A] {B : Chart t s r A}

namespace Position
variable (p : Position C H B)

variable {H' : Subgroup (V ≃ₗ[ℂ] V)} {f : V ≃ₗ[ℂ] V} (q : Position C H' B)

variable {e : Perm (LinesOf t s r A)}

theorem allowed (hf : f ∈ C.realGroup) (he : Carries (p.through q f) e) : Allowed B.data e := by
  obtain ⟨_,h⟩ := he
  exact (p.through_real q hf).allowed h

theorem orbit (h : Sends C f H H') :
    ∃! e : Perm (LinesOf t s r A), Carries (p.through q f) e := by
  obtain ⟨d,c,hc⟩ := p.lines q h
  exact ⟨d,⟨c,hc⟩,fun _ hd ↦ hd.unique ⟨c,hc⟩⟩

theorem transport_iff (he : Carries (p.through q f) e) (h : H) (k : H') :
    (∀ x, f (h.val x) = k.val (f x)) ↔ (p.torus h).val = (q.torus k).val ∘ e :=
  (p.transport q h k).trans (he.transport _ _)

theorem carries_sends (hf : f ∈ C.realGroup) (he : Carries (p.through q f) e) :
    Sends C f H H' := by
  have h := (B.allowed_iff e).mp (p.allowed q hf he)
  have hc : Commute e (Lines.bar t s r A) := h.2.1.1
  have hi : PairedLines e.symm := by
    intro x
    apply e.injective
    rw [e.apply_symm_apply,h.1 (e.symm x),e.apply_symm_apply]
  apply p.sends q hf
  constructor
  · intro z hz
    refine ⟨_,pullback hi (show Commute e.symm _ from hc.inv_left) hz,(he.transport _ _).mpr ?_⟩
    funext i
    simp
  · intro w hw
    exact ⟨_,pullback h.1 hc hw,(he.transport _ _).mpr rfl⟩

include p q in
theorem normalizer (e : Perm (LinesOf t s r A)) :
    (∃ f, Sends C f H H' ∧ Carries (p.through q f) e) ↔ Allowed B.data e := by
  constructor
  · rintro ⟨f,hf,hc⟩
    exact p.allowed q hf.real hc
  · intro he
    let l := B.lift e he
    have hm : Carries (p.through q (p.move q l.iso).map) e := by
      rw [p.through_move]
      exact ⟨_,l.lines⟩
    exact ⟨_,p.carries_sends q (p.move_real q _) hm,hm⟩

include p q in
theorem conjugate : Regular.Orth C H H' := by
  have he : Allowed B.data 1 := ⟨fun _ ↦ rfl,fun _ ↦ rfl,fun _ _ ↦ rfl⟩
  obtain ⟨f,hf,_⟩ := (p.normalizer q _).mpr he
  exact ⟨f,hf⟩

end Position

end BMSZ.Counting.RealMatrix.Standard
