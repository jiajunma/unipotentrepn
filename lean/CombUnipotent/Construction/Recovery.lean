import CombUnipotent.Construction.Node

/-! # What is determined by the associated cycle in Theorem 5.2? -/

namespace BMSZ.Construction.Node
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {a : ℕ} {e f : Fin 2}

theorem bd_of_double (p : Node xs) (h : twists xs p.kind ≠ 1) : BDInput xs p.t p.w := by
  have hb : p.kind = .B ∨ p.kind = .D ∧ xs ≠ [] := by
    by_contra hn
    simp [twists,hn] at h
  apply BDInput.of_mem p.valid p.mem
  · unfold kind at hb
    cases he : p.t.γ <;> first | decide | simp [he,ordinary] at hb
  · intro hd
    simp [kind,hd,ordinary] at hb
    exact hb

/-- The outer twist is recovered even when the partition is empty. -/
theorem determinant {p q : Node xs} (hk : p.kind = q.kind)
    (he : e.val < twists xs p.kind) (hf : f.val < twists xs q.kind)
    (hc : p.cycle e = q.cycle f) : e = f := by
  rw [← hk] at hf
  by_cases h : twists xs p.kind = 1
  · omega
  exact (prop_11_12 (p.bd_of_double h) (q.bd_of_double (hk ▸ h)) hk hc).1

/-- Both cases of the cycle comparison in §5. The inputs do not need
to be quasi-distinguished. It is essential to retain the marks. -/
theorem source_data {p q : Node (a :: xs)} (hk : p.kind = q.kind)
    (hc : p.cycle 0 = q.cycle 0) :
    p.source.sign = q.source.sign ∧ p.pre = q.pre ∧ p.post = q.post := by
  rcases p.type_cases with ho|hm
  · have hq : PBP.IsB q.t.γ ∨ q.t.γ = .D :=
      (orthogonal_cases ho hk).elim (fun h ↦ .inl h.2) (fun h ↦ .inr h.2)
    have he := (prop_11_12 (p.bd ho) (q.bd hq) hk hc).2.1
    refine ⟨orth_source hk ho,?_⟩
    simp only [pre,post,kind,orth ho,orth hq,↓reduceIte,he,and_self]
  · have hg := same_symp hm (show ordinary p.t.γ = ordinary q.t.γ from hk)
    have hq := q.mem
    rw [← hg] at hq
    simp only [cycle,ACResult.pre_zero] at hc
    obtain ⟨hs,hw⟩ := prop_11_17_b p.valid hm p.mem hq p.t.isDescent_descended
      q.t.isDescent_descended hc
    refine ⟨hs,?_⟩
    simp only [pre,post,kind,← hg,symp hm,Bool.false_eq_true,↓reduceIte,hw,and_self]

/-- The purely combinatorial observation at each successive descent.
It omits the painting, both twists, and the selection. -/
noncomputable def history : {xs : DualPart} → Node xs → List ILS.MarkedCycle
  | [],p => [p.cycle 0]
  | _::_,p => p.cycle 0 :: history p.source

theorem history_injective {p q : Node xs} (hk : p.kind = q.kind) (hz : p.sign = q.sign)
    (hh : p.history = q.history) : p = q := by
  induction xs with
  | nil => exact eq_of_empty hk hz
  | cons a xs ih =>
    rw [history,history,List.cons.injEq] at hh
    obtain ⟨hs,hi,ho⟩ := source_data hk hh.1
    exact recover hk hz (ih (by rw [source_kind,source_kind,hk]) hs hh.2) hi ho

end BMSZ.Construction.Node
