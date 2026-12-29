import CombUnipotent.Symmetric.MarkedSheetParameter

/-! # Transport of the complete character family in both unitary cases -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.SheetParameter
open Module Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature _root_.BMSZ.Counting.Symmetric.Marked.Frame

variable {n : ℕ} {g : GroupLabel} {s : Signs} {w : Fin n → ℤ} {σ : S n}

theorem plain_agrees (P Q : SheetParameter (false, s) w) {k : group (false, s)}
    (hk : Carries P.B Q.B σ (Sheet.linear (false, s) k)) (ho : Q.order * σ = P.order)
    (hm : σ • P.x = Q.x) : P.triple.Agrees Q.triple k := by
  have hp : P.x.Matches Q.x σ := ((P.x.move_iff Q.x σ).mp hm).1
  refine (P.triple.agrees_iff Q.triple (P.frame.plainEquiv rfl) (Q.frame.plainEquiv rfl)
    (hp.relabel true) (P.frame.plain_conjugate Q.frame rfl hk hp)).mpr ?_
  intro ν z
  exact (P.plain_character ν z).trans
    ((hp.unitary ho (matchingSigns_move hm _) P.ordinary Q.ordinary ν z).trans
      (Q.plain_character ν (hp.relabel true z)).symm)

theorem cover_agrees (P Q : SheetParameter (true, s) w) {k : group (true, s)}
    (hk : Carries P.B Q.B σ (Sheet.linear (true, s) k)) (ho : Q.order * σ = P.order)
    (hm : σ • P.x = Q.x) : P.triple.Agrees Q.triple k := by
  have hp : P.x.Matches Q.x σ := ((P.x.move_iff Q.x σ).mp hm).1
  refine (P.triple.agrees_iff Q.triple P.frame.coverEquiv Q.frame.coverEquiv
    hp.relabelCover (P.frame.cover_conjugate Q.frame hk hp)).mpr ?_
  intro ν z
  exact (P.cover_character ν z).trans
    ((hp.covered ho (matchingSigns_move hm _) P.genuine Q.genuine ν z).trans
      (Q.cover_character ν (hp.relabelCover z)).symm)

variable (P Q : SheetParameter g w)

theorem agrees {k : group g} (hk : Carries P.B Q.B σ (Sheet.linear g k))
    (ho : Q.order * σ = P.order) (hm : σ • P.x = Q.x) : P.triple.Agrees Q.triple k := by
  rcases g with ⟨_|_, s⟩
  · exact P.plain_agrees Q hk ho hm
  · exact P.cover_agrees Q hk ho hm

theorem transport_iff (σ : S n) :
    (∃ k : group g, Carries P.B Q.B σ (Sheet.linear g k)) ↔ σ • P.x = Q.x := by
  rw [sheet_transport_iff P.frame Q.frame, P.marks, Q.marks]

theorem conjugate_iff : P.triple.Conjugate Q.triple ↔ P.tag = Q.tag := by
  rw [P.triple.conjugate_iff Q.triple Q.frame.sheet_separates]
  constructor
  · rintro ⟨σ, k, hk, ho, _⟩
    have hm := (P.transport_iff Q σ).mp ⟨k, hk⟩
    change Q.order * σ = P.order at ho
    rw [tag, tag, ← ho, mul_smul, hm]
  · intro ht
    let σ := Q.order⁻¹ * P.order
    have ho : Q.order * σ = P.order := mul_inv_cancel_left _ _
    have hm : σ • P.x = Q.x := by
      rw [show σ = Q.order⁻¹ * P.order from rfl, mul_smul, ← tag, ht, tag, inv_smul_smul]
    obtain ⟨k, hk⟩ := (P.transport_iff Q σ).mpr hm
    exact ⟨σ, k, hk, ho, P.agrees Q hk ho hm⟩

end BMSZ.Counting.Symmetric.Marked.SheetParameter
