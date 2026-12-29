import CombUnipotent.Homogeneous.DoubleRankNaive
import CombUnipotent.Homogeneous.DoubleRankCut

/-! # The actual second descent in the naive and orthogonal cases -/

noncomputable section
namespace BMSZ.Homogeneous
open BMSZ.Orbit SYD
open scoped Classical

variable {xs : DualPart} {F E Z : SYD} {b : Analysis.Kind} {a p q : Signs}

variable (h : Situation b xs E) (hn : 2 ≤ xs.sum)
  (ht : Typed b.dual Z) (hz : HasShape Z (doubledOrbit b xs (cols E).sum))
  (hq : sig Z = q)

include h hn ht hz hq in
theorem naive_second_coordinate (ho : orthogonal b = false ∨ quaternionic b)
    (hf : Typed b F) (hc : HasShape F xs) :
    viaNaive b.dual F q basis (point Z) = rankUnit (Descends Z F) := by
  have hs := second_situation h.good h.part hn hf hc
  have he := (hc.size h.part.sorted).trans (second_naive h.good h.part ho)
  rw [grows_iff hs he ht hz hq,viaNaive]
  by_cases h' : base F ≤ q ∧ RowOK b.dual (q - base F)
  · rw [ite_eq_left h',single_coordinate,and_iff_right h'.1,and_iff_right h'.2]
  rw [ite_eq_right h',zero_apply,rankUnit,ite_eq_right]
  exact fun he' ↦ h' ⟨he'.1,he'.2.1⟩

include h hn ht hz hq in
theorem finish_coordinate (ho : b = .C ∨ b = .M) (hf : Typed b F) (hc : HasShape F xs) :
    finishBD q F (point Z) = rankUnit (Descends Z F) := by
  have hu : RowOK b.dual (q - base F) := by
    rcases ho with rfl | rfl <;> simp [RowOK,oddFree,quaternionic,Analysis.Kind.dual]
  have hv := naive_second_coordinate h hn ht hz hq
    (Or.inl (by rcases ho with rfl | rfl <;> rfl)) hf hc
  simpa only [viaNaive,hu,and_true,finishBD] using hv

include h hn ht hz hq in
/-- Each admissible intermediate signature contributes exactly one
copy in a quaternionic row if its two moments occur. -/
theorem quaternionic_coordinate (ho : quaternionic b) (hp : p.1 + p.2 = xs.sum) :
    twiceNaive b E p q (point Z) = rankUnit (through b xs E p Z) := by
  have he := h.good.naive (Or.inr ho)
  rw [through_grows h he hp,twiceNaive,viaNaive]
  by_cases h' : base E ≤ p ∧ RowOK b (p - base E)
  · rw [ite_eq_left h',and_iff_right h'.1,and_iff_right h'.2]
    exact naive_second_coordinate h hn ht hz hq (Or.inr ho) ⟨h'.2,h.typed⟩
      (h.grow_shape (by omega) hp (SYD.sub_add h'.1))
  rw [ite_eq_right h',zero_apply,rankUnit,ite_eq_right]
  exact fun he' ↦ h' ⟨he'.1,he'.2.1⟩

include h hn hz in
/-- The excess in the second orthogonal step is one. For the
fixed signature, a cut is attempted only in the inserted rows. -/
theorem orthogonal_coordinate (ho : b = .B ∨ b = .D) (hp : p.1 + p.2 = xs.sum) :
    SYD.Bundle.bd E p (fun _ ↦ 1) (point Z) = rankUnit (through b xs E p Z) := by
  have hu : RowOK b (p - base E) := by
    rcases ho with rfl | rfl <;> simp [RowOK,oddFree,quaternionic]
  have hf : orthogonal b := by rcases ho with rfl | rfl <;> rfl
  have hq' : ¬ quaternionic b := by rcases ho with rfl | rfl <;> decide
  have he := h.good.naive (Or.inl hf)
  rw [through_grows h he hp,SYD.Bundle.bd,and_iff_right hu]
  by_cases hl : base E ≤ p
  · have hc := h.grow_shape (by omega) hp (SYD.sub_add hl)
    have hv := second_situation h.good h.part hn
      (show Typed b ((p - base E) :: E) from ⟨hu,h.typed⟩) hc
    have hr : (cols ((p - base E) :: E)).sum ≠
        (doubledOrbit b xs (cols E).sum).tail.sum := by
      rw [hc.size h.part.sorted]
      have := second_extra h.good h.part hf hq'
      omega
    have hc' : SYD.Bundle.Full ((p - base E) :: E) 1 (fun _ ↦ 1) := fun _ _ _ ↦ rfl
    rw [ite_eq_left hl,and_iff_right hl,SYD.Bundle.cut_full hc',Nat.cast_one,one_smul,
      cut_coordinate hv hr hz]
  simp [hl,rankUnit]

end BMSZ.Homogeneous
