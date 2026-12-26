import CombUnipotent.Orbit.RealSplitting
import CombUnipotent.Orbit.SignedInduction

/-! # All possible signatures above an unsigned partition -/

namespace BMSZ.Orbit
open Analysis SYD

variable {s : Kind} {xs : DualPart} {E : SYD} {z : Signs}

/-- The number of boxes in even-numbered columns, starting at column one.
Equivalently each row of length d contributes floor(d/2). -/
def halfArea : DualPart → ℕ
  | [] | [_] => 0
  | _ :: y :: xs => y + halfArea xs

theorem SYD.halfArea_le (E : SYD) : eqPair (halfArea (cols E)) ≤ sig E := by
  match E with
  | [] => exact le_rfl
  | [a] => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | a :: b :: E =>
    obtain ⟨h,k⟩ := halfArea_le E
    simp only [eqPair] at h k
    rw [sig_pair,cols,cols,halfArea,rows]
    constructor <;> simp only [eqPair] <;> omega

theorem EvenRows.halfArea_eq {xs : DualPart} (h : EvenRows xs) : 2 * halfArea xs = xs.sum := by
  match xs with
  | [] => rfl
  | [x] =>
    have hx : x = 0 := h 0
    simp [hx,halfArea]
  | x :: y :: xs =>
    have he : x = y := h 0
    have ht : EvenRows xs := by
      intro i
      have := h (i+1)
      rw [Nat.mul_succ,show 2*i+2+1 = (2*i+1)+2 by omega] at this
      exact this
    simp only [List.sum_cons,halfArea]
    have := ht.halfArea_eq
    omega

theorem SYD.Typed.even_columns {s : Kind} {E : SYD} (h : Typed s E) (hq : quaternionic s) :
    ∀ x ∈ cols E, x % 2 = 0 := by
  match E with
  | [] => simp [cols]
  | a :: E =>
    rw [cols,List.forall_mem_cons]
    exact ⟨h.rows_even hq,h.2.even_columns (by simpa using hq)⟩

theorem even_halfArea {xs : DualPart} (he : ∀ x ∈ xs, x % 2 = 0) : halfArea xs % 2 = 0 := by
  match xs with
  | [] | [_] => rfl
  | x :: y :: xs =>
    simp only [List.forall_mem_cons] at he
    rw [halfArea,Nat.add_mod,he.2.1,even_halfArea he.2.2]

theorem Partition.typed (hp : Partition (orthogonal s) xs)
    (he : quaternionic s → ∀ x ∈ xs, x % 2 = 0) :
    ∃ E, Typed s E ∧ cols E = xs := by
  by_cases hq : quaternionic s
  · induction xs generalizing s with
    | nil => exact ⟨[],trivial,rfl⟩
    | cons x xs ih =>
      obtain ⟨h₀,h₁⟩ := List.forall_mem_cons.mp (he hq)
      have hq' : quaternionic s.dual := by simpa using hq
      obtain ⟨hk,hs⟩ := sorted_cons.mp hp.sorted
      obtain ⟨E,ht,rfl⟩ := ih (s := s.dual) ⟨hs,by
        rw [orthogonal_dual]; exact ((parity_cons _ _ _).mp hp.parity).1⟩ (fun _ ↦ h₁) hq'
      rw [first_cols] at hk
      have hr := ht.rows_even hq'
      have h : ∃ a : Signs, RowOK s a ∧ a.1 + a.2 + rows E = x := by
        by_cases ho : oddFree s
        · exact ⟨(x-rows E,0),by simp [RowOK,ho,bothEven]; omega,by dsimp; omega⟩
        · exact ⟨eqPair ((x-rows E)/2),by simp [RowOK,ho,eqPair],by simp only [eqPair]; omega⟩
      obtain ⟨a,ha,hx⟩ := h
      exact ⟨a::E,⟨ha,ht⟩,by rw [cols,rows,hx]⟩
  exact hp.signed (by simpa using hq)

/-- Redistribute the free signs, while keeping the row lengths fixed.
In the quaternionic case use only even splits. -/
theorem SYD.Typed.reassign {E : SYD} {z : Signs} (h : Typed s E) (ho : oddFree s)
    (hz : RowOK s z) (ht : z.1 + z.2 = (cols E).sum)
    (hl : eqPair (halfArea (cols E)) ≤ z) :
    ∃ F, Typed s F ∧ cols F = cols E ∧ sig F = z := by
  match E with
  | [] =>
    change z.1 + z.2 = 0 at ht
    exact ⟨[],trivial,rfl,Prod.ext (show 0 = _ by omega) (show 0 = _ by omega)⟩
  | [a] =>
    simp only [cols,rows,List.sum_cons,List.sum_nil,add_zero] at ht
    exact ⟨[z],⟨hz,trivial⟩,by simp [cols,rows,ht],by simp [sig,fc]⟩
  | a :: b :: E =>
    have hr := h.2.2
    rw [dual_dual] at hr
    have hm := halfArea_le E
    have hp := sig_total E
    let y := b.1 + b.2 + rows E
    let p := z - eqPair (y + halfArea (cols E))
    have h₁ : y + halfArea (cols E) ≤ z.1 := hl.1
    have h₂ : y + halfArea (cols E) ≤ z.2 := hl.2
    change z.1 + z.2 = a.1+a.2+y+(y+(cols E).sum) at ht
    have hy (hq : quaternionic s) : y%2 = 0 := h.2.rows_even (by simpa using hq)
    obtain ⟨c,hc⟩ := splits_nonempty (s := s) (p := p) (t := a.1+a.2) (by
      have h₃ : halfArea (cols E) ≤ (sig E).1 := hm.1
      have h₄ : halfArea (cols E) ≤ (sig E).2 := hm.2
      simp only [p,Prod.fst_sub,Prod.snd_sub,eqPair]
      omega) (by
      intro hq
      have ha := h.1
      simp only [RowOK,ho,hq,ite_true,true_implies,bothEven] at ha hz
      have := hy hq
      have := even_halfArea (hr.even_columns hq)
      simp only [bothEven,p,Prod.fst_sub,Prod.snd_sub,eqPair]
      omega)
    obtain ⟨hv,⟨h₃,h₄⟩,hq⟩ := mem_splits.mp hc
    simp only [p,Prod.fst_sub,Prod.snd_sub,eqPair] at h₃ h₄
    have hw : RowOK s c := by simpa [RowOK,ho] using hq
    have hd : RowOK s (eqPair y) := by
      simp only [RowOK,ho,ite_true,bothEven,eqPair]; exact fun hq ↦ ⟨hy hq,hy hq⟩
    obtain ⟨F,hf,hg,hs⟩ := hr.reassign ho ((hz.sub hw).sub hd) (by
      simp only [Prod.fst_sub,Prod.snd_sub,eqPair]; omega) (by
      constructor <;> simp only [Prod.fst_sub,Prod.snd_sub,eqPair] <;> omega)
    have hx : rows F = rows E := by rw [← first_cols,hg,first_cols]
    refine ⟨c::b::F,⟨hw,h.2.1,by rwa [dual_dual]⟩,?_,?_⟩
    · simp only [cols,rows,hx,hg,hv]
    · rw [sig_pair,hs,hx]
      dsimp [y] at *
      apply Prod.ext <;> dsimp [eqPair] <;> omega

end BMSZ.Orbit
