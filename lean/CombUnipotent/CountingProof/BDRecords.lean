import CombUnipotent.CountingProof.SelectedSymbol

/-!
# Double descent with (2,3) unselected

There is no restriction on later decisions. In particular the target
of the double descent can itself have a selected leading pair.
-/

namespace DualPart.Counting
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {x y : ℕ} {τ σ υ ρ : PBP}
  {c : TailClass} {u : Exponent}

theorem bd_word (h : OrbitInput (x :: dp) (bdLabel b)) (hn : 0 ∉ w)
    (ht : τ ∈ bdList (x :: dp) b w) : τ.selectedTail = τ.paperTailSymbols := by
  have hh := bd_tail h ht
  obtain ⟨ha,hτ⟩ := mem_bdList.mp ht
  have hr := row_le (x :: dp) (show 2 ≤ 3 by decide)
  rcases bd_orthogonal ha with hb|hd
  · obtain ⟨hp,_,hq⟩ := B_heights hb hτ hn
    exact PBP.selectedTail_B hb (by omega)
  rw [hd] at hτ
  obtain ⟨hp,hq,h₂⟩ := D_heights hτ hn
  have hx : 0 < row (x :: dp) 1 := by rw [row,h.regular]; exact h.head_pos
  exact PBP.selectedTail_D hd (by omega) (by omega)

theorem bd_numbers (h : OrbitInput (x :: y :: dp) (bdLabel b)) (hn : 0 ∉ w)
    (ht : τ ∈ bdList (x :: y :: dp) b w) (a : τ.IsDescent υ) (d : υ.IsDescent ρ) :
    τ.paperTailSymbols.length = (x-y)/2+1 ∧ τ.signature = combined (y-1) (τ.tailExp,ρ) := by
  obtain ⟨he,hτ⟩ := mem_bdList.mp ht
  have hr₁ : row (x :: y :: dp) 1 = x := by rw [row,h.regular]; rfl
  have hr₂ : row (x :: y :: dp) 2 = y := by rw [row,h.regular]; rfl
  have hx := h.head_mod
  have hy := h.tail.head_mod
  have hl := h.head_ge
  have hp := h.tail.head_pos
  rcases bd_cases he with ⟨rfl,hb⟩|⟨rfl,hd⟩
  · have hs := PBP.twoStep_signature_B hb a d (B_bound hb hτ)
    obtain ⟨e,f,_⟩ := B_heights hb hτ hn
    rw [hr₂] at e
    rw [hr₁] at f
    rw [← τ.tailExp_cast,e,Prod.mk.injEq] at hs
    rw [τ.paperTailSymbols_length_B hb,PBP.tailLen_B,e,f]
    simp only [bdLabel,↓reduceIte,RootType.dualDescent,oddRows,Bool.toNat_false,
      Prod.fst_add,Prod.snd_add,combined,Prod.ext_iff] at hx hy hs ⊢
    omega
  · have hs := PBP.twoStep_signature_D hd a d
    rw [hd] at hτ
    obtain ⟨e,f,_⟩ := D_heights hτ hn
    rw [hr₁] at e
    rw [hr₂] at f
    rw [← τ.tailExp_cast,f,Prod.mk.injEq] at hs
    rw [τ.paperTailSymbols_length_D hd,PBP.tailLen_D,e,f]
    simp only [bdLabel,reduceCtorEq,↓reduceIte,RootType.dualDescent,oddRows,Bool.toNat_true,
      Prod.fst_add,Prod.snd_add,combined,Prod.ext_iff] at hx hy hs ⊢
    omega

theorem record_injective (h : OrbitInput (x :: dp) (bdLabel b))
    (ht : τ ∈ bdList (x :: dp) b w) (hs : σ ∈ bdList (x :: dp) b w)
    (hc : tailClass τ = tailClass σ) (he : record τ = record σ) : τ = σ := by
  simp only [record,Prod.mk.injEq] at he
  obtain ⟨hu,hd⟩ := he
  have hp := (bd_tail h ht).perm_of_class (bd_tail h hs) hc hu
  obtain ⟨ha,hτ⟩ := mem_bdList.mp ht
  obtain ⟨hb,hσ⟩ := mem_bdList.mp hs
  have ho := ha.trans hb.symm
  obtain ⟨_,e,f⟩ := (mem_atSelection _ _ _ _).mp hτ
  obtain ⟨_,e',f'⟩ := (mem_atSelection _ _ _ _).mp hσ
  rw [shapes_of_ordinary ho] at e f
  have hi : σ.descended.IsDescent τ.descended.descended :=
    by rw [hd]; exact σ.descended.isDescent_descended
  rcases orthogonal_cases (bd_orthogonal ha) ho with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact PBP.double_injective_B h₁ h₂ (e.trans e'.symm) (f.trans f'.symm)
      (B_bound h₁ hτ) τ.isDescent_descended τ.descended.isDescent_descended
      σ.isDescent_descended hi hp
  · exact PBP.double_injective_D h₁ h₂ (e.trans e'.symm) (f.trans f'.symm)
      τ.isDescent_descended τ.descended.isDescent_descended σ.isDescent_descended hi hp

theorem bd_cm_orbit (h : OrbitInput (x :: dp) (bdLabel b)) : OrbitInput dp (cmLabel b) := by
  cases b <;> exact h.tail

theorem tie_image (h : OrbitInput (x :: y :: dp) (bdLabel b)) (hn : 0 ∉ w)
    (ht : τ ∈ bdList (x :: y :: dp) b w) (a : τ.IsDescent υ) (d : υ.IsDescent ρ)
    (he : y = first dp) :
    tailClass ρ = .DD ∨ (tailClass ρ = .RC ∧ HasSC (tailClass τ) τ.tailExp) := by
  have hρ := cm_descent (bd_cm_orbit h) (bd_descent h ht a) hn d
  have hh : ρ.HasTail := by
    cases dp with
    | nil => exact (h.tail.head_pos.ne' he).elim
    | cons z ds => exact bd_tail (bd_rest h) hρ
  obtain ⟨z,hz⟩ := hh.symbol
  rw [(bd_tail h ht).hasSC]
  obtain ⟨ho,hτ⟩ := mem_bdList.mp ht
  have hr₂ : row (x :: y :: dp) 2 = y := by rw [row,h.regular]; rfl
  have hr₃ : row (x :: y :: dp) 3 = first dp := by rw [row,h.regular]; rfl
  have hy := h.tail.head_pos
  have hx := h.tail.head_mod
  have him : τ.BalancedImage z := by
    rcases bd_cases ho with ⟨rfl,hb⟩|⟨rfl,hd⟩
    · obtain ⟨e,_,f⟩ := B_heights hb hτ hn
      change y % 2 = 0 at hx
      exact PBP.balanced_image_B hb a d (by omega) (by omega) hh hz
    · rw [hd] at hτ
      obtain ⟨_,e,f⟩ := D_heights hτ hn
      exact PBP.balanced_image_D hd a d (by omega) hh hz
  rcases him with rfl|⟨(rfl|rfl),ha⟩ <;> simp [tailClass,hz] <;> exact ha

theorem record_mem (h : OrbitInput (x :: y :: dp) (bdLabel b)) (hn : 0 ∉ w)
    (ht : τ ∈ part (bdList (x :: y :: dp) b w) c) :
    record τ ∈ candidates ((x-y)/2+1) (decide (first dp < y)) (bdList dp b w.descendCM) c := by
  obtain ⟨ht',rfl⟩ := mem_part.mp ht
  have a := τ.isDescent_descended
  have d := τ.descended.isDescent_descended
  have hu := (bd_tail h ht').mem_tail
  rw [(bd_numbers h hn ht' a d).1] at hu
  refine (mem_candidates (Nat.succ_pos _)).mpr
    ⟨hu,cm_descent (bd_cm_orbit h) (bd_descent h ht' a) hn d,?_⟩
  intro he
  have hle : first dp ≤ y := by cases dp with
    | nil => exact Nat.zero_le _
    | cons _ _ => exact h.tail.head_ge
  simp at he
  exact tie_image h hn ht' a d (by omega)

end DualPart.Counting

namespace DualPart.Counting
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {x y : ℕ} {ρ : PBP}
  {c : TailClass} {u : Exponent}

theorem record_perm (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (hn : 0 ∉ w) (c : TailClass) :
    ((part (bdList (x :: y :: dp) b w) c).map record).Perm
      (candidates ((x-y)/2+1) (decide (first dp < y)) (bdList dp b w.descendCM) c) := by
  have hi : ((part (bdList (x :: y :: dp) b w) c).map record).Nodup := by
    refine (nodup_part (nodup_bdList _ _ _)).map_on ?_
    intro τ ht σ hs he
    obtain ⟨hτ,hc⟩ := mem_part.mp ht
    obtain ⟨hσ,hc'⟩ := mem_part.mp hs
    exact record_injective h hτ hσ (hc.trans hc'.symm) he
  apply (hi.subperm ?_).perm_of_length_le
  · have hl := (byTail_recovers h hw c).length_eq
    have hr := ((byTail_recovers (bd_rest h) (h.double_selection hw)).candidates
      ((x-y)/2+1) (y-1) (decide (first dp < y)) c).length_eq
    rw [recurse_pair,List.length_map] at hl
    rw [List.length_map] at hr ⊢
    exact (hr.trans hl.symm).le
  · intro r hr
    obtain ⟨τ,ht,rfl⟩ := List.mem_map.mp hr
    exact record_mem h hn ht

theorem record_inverse (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (hn : 0 ∉ w) :
    (∃! τ : PBP, τ ∈ bdList (x :: y :: dp) b w ∧ tailClass τ = c ∧
      τ.tailExp = u ∧ τ.descended.descended = ρ) ↔
    u ∈ (tailD ((x-y)/2+1)).get c ∧ ρ ∈ bdList dp b w.descendCM ∧
      (y = first dp → tailClass ρ = .DD ∨ (tailClass ρ = .RC ∧ HasSC c u)) := by
  have hp := record_perm h hw hn c
  have hle : first dp ≤ y := by
    cases dp with
    | nil => exact Nat.zero_le _
    | cons _ _ => exact h.tail.head_ge
  have he : decide (first dp < y) = false ↔ y = first dp := by simp; omega
  rw [← he,← mem_candidates (Nat.succ_pos _),← hp.mem_iff,List.mem_map]
  simp only [record,Prod.mk.injEq,mem_part]
  constructor
  · rintro ⟨τ,⟨ht,hc,hu,hd⟩,_⟩
    exact ⟨τ,⟨ht,hc⟩,hu,hd⟩
  · rintro ⟨τ,⟨ht,hc⟩,hu,hd⟩
    refine ⟨τ,⟨ht,hc,hu,hd⟩,?_⟩
    rintro σ ⟨hs,hc',hu',hd'⟩
    exact record_injective h hs ht (hc'.trans hc.symm)
      (by simp only [record,hu,hu',hd,hd'])

end DualPart.Counting
