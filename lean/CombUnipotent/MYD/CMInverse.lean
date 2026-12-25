import CombUnipotent.MYD.CycleNonzero
import CombUnipotent.CountingProof.CorrespondenceC
import CombUnipotent.CountingProof.Prop10_8_M

/-!
# Inverting the C and M descents

The counting proofs construct lifts for given shapes. Here we identify
their checked descents, and express the bottom-cell test in terms of
the corrected tail used in the construction paper.
-/

namespace PBP
variable {τ ρ : PBP}

theorem tail_s_D (hg : τ.γ = .D) (ht : τ.HasTail) :
    τ.paperTailSymbol = some .s ↔ τ.P.paint (τ.P.shape.colLen 0 - 1) 0 = .s := by
  have hl : τ.Q.shape.colLen 0 < τ.P.shape.colLen 0 := by
    simpa [HasTail,hg] using ht
  let i := τ.P.shape.colLen 0 - 1
  have hi : τ.P.shape.colLen 0 = i + 1 := (Nat.sub_add_cancel (by omega)).symm
  constructor
  · intro he
    by_contra hn
    have hh := (ht.D_last he hg hi hn).1
    simp at hh
  · intro he
    have hn : ¬ τ.correctD := by
      intro h
      have hm : τ.P.shape.colLen 1 = τ.Q.shape.colLen 0 + 1 := h.1
      have := h.2.2.2 (τ.P.shape.colLen 0 - 1) (by omega) (by omega)
      simp [he] at this
    rw [← paperTailSignature_fst_zero_iff ht, fst_zero]
    intro x hx
    simp only [paperTailSymbols,hg,ite_eq_right hn,excessD_mem] at hx
    obtain ⟨j,_,hj,rfl⟩ := hx
    have hm := τ.mono_P j 0 i 0 (by omega) le_rfl (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    have hnd : τ.P.paint j 0 ≠ .dot := by
      intro hd
      have := YoungDiagram.mem_iff_lt_colLen.mp
        ((τ.dot_match _ _).mp ⟨YoungDiagram.mem_iff_lt_colLen.mpr hj,hd⟩).1
      omega
    change τ.P.paint i 0 = .s at he
    rw [he] at hm
    revert hm hnd
    cases τ.P.paint j 0 <;> decide

theorem tail_s_Bminus (hg : τ.γ = .Bminus) (ht : τ.HasTail)
    (hp : 0 < τ.Q.shape.colLen 0) :
    τ.paperTailSymbol = some .s ↔
      (τ.Q.paint (τ.Q.shape.colLen 0 - 1) 0).layerOrd ≤ 1 := by
  let i := τ.Q.shape.colLen 0 - 1
  have hi : τ.Q.shape.colLen 0 = i + 1 := (Nat.sub_add_cancel hp).symm
  have hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0 := by simpa [HasTail,hg] using ht
  constructor
  · intro he
    by_contra hn
    have hd : τ.Q.paint i 0 ≠ .dot := fun e ↦ hn (by change (τ.Q.paint i 0).layerOrd ≤ 1; rw [e]; decide)
    have hs : τ.Q.paint i 0 ≠ .s := fun e ↦ hn (by change (τ.Q.paint i 0).layerOrd ≤ 1; rw [e]; decide)
    have hh := (ht.B_last he (.inr hg) hi hs hd).1
    simp at hh
  · intro he
    have hu (j : ℕ) (hj : j ≤ i) : τ.Q.paint j 0 = .dot ∨ τ.Q.paint j 0 = .s := by
      have hm := (τ.mono_Q j 0 i 0 hj le_rfl (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))).trans he
      revert hm
      cases τ.Q.paint j 0 <;> decide
    rw [← paperTailSignature_fst_zero_iff ht, fst_zero]
    intro x hx
    rw [full_B (.inr hg), List.mem_cons, excessB_mem] at hx
    rcases hx with rfl | ⟨j,hj,hj',rfl⟩
    · have := hu (τ.P.shape.colLen 0 - 1) (by omega)
      simp [tailExtraB,hg,this]
    · rcases hu j (by omega) with e|e
      · exact (Nat.not_lt_of_le hj (YoungDiagram.mem_iff_lt_colLen.mp
          ((τ.dot_match j 0).mpr ⟨YoungDiagram.mem_iff_lt_colLen.mpr hj',e⟩).1)).elim
      · exact e

theorem C_descent {P Q : YoungDiagram} (t : PBPSet .C P Q) (hl : Q.shiftLeft ≤ P) :
    t.val.IsDescent (descentCD_PBP t hl).val := by
  have hg := t.prop.1
  refine ⟨?_,?_,?_,fun i j _ ↦ ?_,fun i j _ ↦ ?_⟩
  · change RootType.D = _
    simp [nextType,hg,descentType]
  · change P = _
    simp [nextShapeP,hg,descentSide,t.prop.2.1]
  · change Q.shiftLeft = _
    simp [nextShapeQ,hg,descentSide,t.prop.2.2]
  · change t.val.descentPaintL_CD i j = _
    simp [nextPaintP,hg]
  · change DRCSymbol.dot = _
    simp [nextPaintQ,hg,descentPaintR_CD]

theorem M_descent (hg : τ.γ = .M) : τ.IsDescent (descentMB_PBP τ hg) := by
  refine ⟨?_,?_,?_,fun i j _ ↦ ?_,fun i j _ ↦ ?_⟩
  · exact (show τ.nextType = τ.descentType_M hg by rw [nextType,dite_eq_left hg]).symm
  · change τ.P.shape.shiftLeft = _
    simp [nextShapeP,hg,descentSide]
  · change τ.Q.shape = _
    simp [nextShapeQ,hg,descentSide]
  · change τ.descentPaintL_MB i j = _
    simp [nextPaintP,hg]
  · change τ.descentPaintR_MB i j = _
    simp [nextPaintQ,hg]

theorem C_preimage {P Q : YoungDiagram} (hg : ρ.γ = .D)
    (hp : ρ.P.shape = P) (hq : ρ.Q.shape = Q.shiftLeft)
    (hs : ∀ i, (i,0) ∈ ρ.P.shape → ρ.P.paint i 0 = .s → i < Q.colLen 0) :
    ∃ τ : PBP, τ.γ = .C ∧ τ.P.shape = P ∧ τ.Q.shape = Q ∧ τ.IsDescent ρ := by
  have hl : Q.shiftLeft ≤ P := by
    rw [← hp,← hq]
    rintro ⟨i,j⟩ hm
    have hh := ρ.sym_Q _ _ hm
    simp only [hg,DRCSymbol.allowed] at hh
    exact ((ρ.dot_match i j).mpr ⟨hm,hh⟩).1
  let r : PBPSet .D P Q.shiftLeft := ⟨ρ,hg,hp,hq⟩
  let t := liftCD_PBP r hl hs
  refine ⟨t.val,t.prop.1,t.prop.2.1,t.prop.2.2,?_⟩
  have h := C_descent t hl
  rw [show descentCD_PBP t hl = r from descentCD_liftCD_round_trip hl r hs] at h
  exact h

theorem M_preimage {P Q : YoungDiagram} (hg : IsB ρ.γ)
    (hp : ρ.P.shape = P.shiftLeft) (hq : ρ.Q.shape = Q)
    (hl : P.shiftLeft ≤ Q) (hl' : Q ≤ P) (hn : 0 < P.colLen 0)
    (hs : P.colLen 0 = Q.colLen 0 → ρ.γ = .Bminus →
        (ρ.Q.paint (Q.colLen 0 - 1) 0).layerOrd > 1) :
    ∃ τ : PBP, τ.γ = .M ∧ τ.P.shape = P ∧ τ.Q.shape = Q ∧ τ.IsDescent ρ := by
  let t := liftBM_naive ρ hg P Q hp hq hl hl' (fun e _ ↦ hs e)
  refine ⟨t,rfl,rfl,rfl,?_⟩
  have hd := M_descent (τ := t) rfl
  rw [show descentMB_PBP t rfl = ρ from
    descentMB_liftBM_naive ρ hg P Q hp hq hl hl' (fun e _ ↦ hs e) hn] at hd
  exact hd

end PBP
