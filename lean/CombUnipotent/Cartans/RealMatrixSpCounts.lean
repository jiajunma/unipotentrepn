import CombUnipotent.Cartans.RealMatrixSpTransfer

/-! # Cartan shape invariants from actual group conjugacy -/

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

variable {t' s' r' : ℕ} {A' : Type} [Fintype A'] {B' : Chart t' s' r' A'}
  {H' : Subgroup (V ≃ₗ[ℂ] V)} {f : V ≃ₗ[ℂ] V} (q : Position C H' B')

include p q in
theorem counts (h : Sends C f H H') :
    t = t' ∧ s + r = s' + r' ∧ Fintype.card A = Fintype.card A' := by
  obtain ⟨e,c,l⟩ := p.lines q h
  have hf := p.through_real q h.real
  have he : Change.count (paired t s r A).real = Change.count (paired t' s' r' A').real :=
    Change.count_eq (e := e) (hf.bar l)
  have hg : Change.count (paired t s r A).grade = Change.count (paired t' s' r' A').grade := by
    apply Change.count_eq (e := e)
    intro i
    change e (B.data.pair (B.data.bar i)) = B'.data.pair (B'.data.bar (e i))
    rw [hf.pair l,hf.bar l]
  rw [split_count,split_count] at he
  rw [compact_count,compact_count] at hg
  have hc := Fintype.card_congr e
  rw [paired_card,paired_card] at hc
  omega

include p in
theorem single_color (hd : C.d = -1) : r = 0 :=
  B.single (p.hd.symm.trans hd)

include p in
theorem no_split (hd : C.ε*C.d = -1) : Fintype.card A = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun a ↦ by rw [p.he,p.hd,B.split a] at hd; norm_num at hd⟩

include p in
theorem compact_signature [FiniteDimensional ℂ V] (hd : C.d = 1) (he : C.ε = -1) :
    C.gradingSignature = (2*t+2*r, 2*t+2*s) := by
  let _ : IsEmpty A := Fintype.card_eq_zero_iff.mp (p.no_split (by rw [he,hd,mul_one]))
  rw [p.signature]
  apply Data.signature_eq
  · rw [paired_card,Fintype.card_eq_zero,add_zero]
  · have hd' : B.data.d = 1 := p.hd.symm.trans hd
    rw [Data.difference _ hd',Fintype.sum_prod_type]
    have hu : B.toSigns.ε = -1 := p.he.symm.trans he
    have hv : B.toSigns.d = 1 := p.hd.symm.trans hd
    norm_num [Chart.data,Signs.model,hu,hv,Doubled,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Signs.k,Signs.j,Signs.phase,Lines.bar,onLines_apply,realAction,complexPair,Lines.compact]
    ring

include p q in
theorem unique_shape [FiniteDimensional ℂ V] (hne : C.d = 1 → C.ε = -1)
    (h : Sends C f H H') :
    t = t' ∧ s = s' ∧ r = r' ∧ Fintype.card A = Fintype.card A' := by
  obtain ⟨ht,hs,ha⟩ := p.counts q h
  rcases mul_self_eq_one_iff.mp C.d_sq with hd|hd
  · have he := (p.compact_signature hd (hne hd)).symm.trans (q.compact_signature hd (hne hd))
    rw [Prod.mk.injEq] at he
    omega
  · have hp := p.single_color hd
    have hq := q.single_color hd
    omega

end Position

end BMSZ.Counting.RealMatrix.Standard
