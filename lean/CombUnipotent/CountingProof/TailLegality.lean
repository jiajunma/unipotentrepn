import CombUnipotent.CountingProof.BDErase
import CombUnipotent.CountingProof.PrintedTail
import CombUnipotent.MYD.TailColumn

/-! # Existence and uniqueness in Counting (10.7)

A candidate word represents a legal column if the letters can be arranged in a
painting of the prescribed D shape. This criterion also covers the formal d at
the empty D input and the extra boundary letter at the empty B input.
-/

namespace DualPart.Counting
open PBP SignatureCounts
variable {dp : DualPart} {γ : RootType} {w : PPSet} {xs : List DRCSymbol}

/-- The single-column target in (10.7) with its prescribed length. -/
abbrev TailColumn (dp : DualPart) := ColumnD ((row dp 1 - row dp 2) / 2)

def FitsTail (dp : DualPart) (xs : List DRCSymbol) : Prop :=
  ∃ s : TailColumn dp, xs.Perm s.val.paperTailSymbols

theorem FitsTail.length (hf : FitsTail dp xs) : xs.length = tailSizeBD dp := by
  obtain ⟨s, hs⟩ := hf
  exact hs.length_eq.trans (column_tail_info s).2.1

theorem FitsTail.count_c (hf : FitsTail dp xs) : xs.count .c ≤ 1 := by
  obtain ⟨s, hs⟩ := hf
  rw [hs.count_eq]
  exact (column_hasTail s).count_c

theorem FitsTail.unique (hf : FitsTail dp xs) :
    ∃! s : TailColumn dp, xs.Perm s.val.paperTailSymbols := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨s, hs, fun u hu ↦ ?_⟩
  have ht := column_hasTail s
  have hl := (column_tail_info s).2.1
  exact (tailColumn_eq ht hl u (hs.symm.trans hu)).symm.trans
    (tailColumn_eq ht hl s (List.Perm.refl _))

private theorem formal_d {xs : List DRCSymbol} (hx : xs = [.d]) (hl : xs.length = tailSizeBD dp) :
    FitsTail dp xs := by
  subst xs
  obtain ⟨s, hc, _⟩ := column_exists (m := (row dp 1 - row dp 2) / 2)
    ((mem_tailD .DD (1, 1) _).mpr ⟨by change 1 = _ + 1 at hl; simp only; omega,
      by exact ⟨Nat.one_pos, Nat.one_pos⟩⟩)
  have he := (column_hasTail s).tailClass_d.mp hc
  have hm := (epsilon_zero_iff_paperTailSymbol_d (column_hasTail s)).mp he
  have hn := ((column_tail_info s).2.1).trans hl.symm
  have hd : .d ∈ s.val.paperTailSymbols := List.argmax_mem hm
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hn
  rw [ha, List.mem_singleton] at hd
  exact ⟨s, by rw [ha, hd]⟩

private theorem without_first (ho : IsB γ ∨ γ = .D) (hn : 0 ∉ w) (t : Paintings dp γ w)
    (hl : t.val.selectedTail.length = tailSizeBD dp) : FitsTail dp t.val.selectedTail := by
  have ht := (mem_atSelection dp γ w t.val).mpr t.property
  have h₁ := row_le dp (show 1 ≤ 2 by decide)
  have h₂ := row_le dp (show 2 ≤ 3 by decide)
  suffices t.val.selectedTail = [.d] ∨
      (t.val.HasTail ∧ t.val.selectedTail = t.val.paperTailSymbols) by
    rcases this with he | ⟨hh, he⟩
    · exact formal_d he hl
    rw [he] at hl ⊢
    exact tailColumn_witness hh hl
  rcases ho with hb | rfl
  · obtain ⟨hp, hq, hr⟩ := B_heights hb ht hn
    have hγ : IsB t.val.γ := t.property.1.symm ▸ hb
    exact .inr ⟨.inl ⟨hγ, by omega⟩, selectedTail_B hγ (by omega)⟩
  obtain ⟨hp, hq, hr⟩ := D_heights ht hn
  by_cases he : t.val.P.shape.colLen 0 = 0
  · exact .inl (by simp [selectedTail, t.property.1, he])
  exact .inr ⟨.inr ⟨t.property.1, by omega⟩, selectedTail_D t.property.1 he (by omega)⟩

theorem selectedTail_fits (h : GoodParity dp γ) (hw : w ∈ selections dp γ)
    (ho : IsB γ ∨ γ = .D) (t : Paintings dp γ w) : FitsTail dp t.val.selectedTail := by
  have hl : t.val.selectedTail.length = tailSizeBD dp := by
    rcases ho with hb | rfl
    · exact selectedTail_length_B h hb t
    exact selectedTail_length_D h t
  rw [← (undoBD_preserves h hw ho t).2] at hl ⊢
  exact without_first ho (Finset.notMem_erase _ _) _ hl

/-- Every allowed selection has a unique legal tail with exactly the corrected letters. -/
theorem selectedTail_unique (h : GoodParity dp γ) (hw : w ∈ selections dp γ)
    (ho : IsB γ ∨ γ = .D) (t : Paintings dp γ w) :
    ∃! s : TailColumn dp, t.val.selectedTail.Perm s.val.paperTailSymbols :=
  (selectedTail_fits h hw ho t).unique

/-- For the specific word given by the printed rule, only these two tests are needed. -/
theorem printedTail_test (h : GoodParity dp γ) (hw : w ∈ selections dp γ)
    (ho : IsB γ ∨ γ = .D) (t : Paintings dp γ w) :
    t.val.printedTail.length = tailSizeBD dp ∧ t.val.printedTail.count .c ≤ 1 ↔
      t.val.printedTail.Perm t.val.selectedTail := by
  constructor
  · rintro ⟨hl, hc⟩
    have hz := (printedTail_length_iff h hw ho t).mp hl
    rcases ho with hb | rfl
    · exact (printedTail_B_iff h hw hb t).mpr hz
    refine (printedTail_D_iff h hw t).mpr ⟨hz, fun he hm ↦ ?_⟩
    have h₁ : t.val.P.shape.colLen 1 = t.val.Q.shape.colLen 0 + 1 := he.1
    have h₂ := t.val.P.shape.colLen_anti 0 1 (by decide)
    rw [printedTail, ite_eq_left t.property.1, ite_eq_right (by omega),
      endpointTail_two_c he hm] at hc
    omega
  · intro hp
    have hf := selectedTail_fits h hw ho t
    exact ⟨hp.length_eq.trans hf.length, (hp.count_eq .c).trans_le hf.count_c⟩

/-- A legal interpretation of the printed word exists exactly when it is the
corrected word as a multiset. In particular it can never give a different legal tail. -/
theorem printedTail_fits_iff (h : GoodParity dp γ) (hw : w ∈ selections dp γ)
    (ho : IsB γ ∨ γ = .D) (t : Paintings dp γ w) :
    FitsTail dp t.val.printedTail ↔ t.val.printedTail.Perm t.val.selectedTail := by
  refine ⟨fun hf ↦ (printedTail_test h hw ho t).mp ⟨hf.length, hf.count_c⟩, ?_⟩
  intro hp
  obtain ⟨s, hs⟩ := selectedTail_fits h hw ho t
  exact ⟨s, hp.trans hs⟩

end DualPart.Counting
