import CombUnipotent.CountingProof.CMDescent

/-! # Exact image of Counting (10.6) for C and metaplectic input -/

namespace DualPart.Counting
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {x : ℕ} {ρ : PBP}

def cmTargets (x : ℕ) (dp : DualPart) (b : Bool) (v : PPSet) : List PBP :=
  let l := bdList dp b v
  if x = first dp then part l .DD ++ part l .RC else l

theorem mem_cmTargets :
    ρ ∈ cmTargets x dp b w ↔ ρ ∈ bdList dp b w ∧ (x = first dp → tailClass ρ ≠ .SS) := by
  unfold cmTargets
  by_cases he : x = first dp
  · simp only [he,ite_true,List.mem_append,mem_part]
    cases tailClass ρ <;> simp
  · simp [he]

theorem cmTargets_nodup (x : ℕ) (dp : DualPart) (b : Bool) (w : PPSet) :
    (cmTargets x dp b w).Nodup := by
  have hh := nodup_bdList dp b w
  simp only [cmTargets]
  split
  · apply List.nodup_append.mpr
    refine ⟨nodup_part hh,nodup_part hh,?_⟩
    rintro τ ht σ hs rfl
    exact absurd ((mem_part.mp ht).2.symm.trans (mem_part.mp hs).2) (by decide)
  · exact hh

theorem cmTargets_length (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) :
    (cmTargets x dp b w.descendCM).length = Fintype.card (Paintings (x :: dp) (cmLabel b) w) := by
  rw [countsCM_all h hw]
  have he : countsCM b (x :: dp) = readCM (decide (x ≠ first dp)) (recurse b dp) := by
    cases dp with
    | nil =>
      have hx := h.head_pos
      have hs : x ≠ first [] := by rw [first]; simpa using hx.ne'
      rw [countsCM,decide_eq_true hs]
      cases b <;> rfl
    | cons y ys =>
      have hx := h.head_ge
      have hs : x ≠ first (y :: ys) ↔ x > y := by rw [first_cons]; omega
      simp only [countsCM,hs]
  rw [he,readCM,evaluate_one]
  have hr := byTail_recovers (cm_orbit_tail h) (cm_selection h hw)
  have len (c) := (hr c).length_eq
  simp only [List.length_map] at len
  by_cases ht : x = first dp
  · simp [cmTargets,ht,len,Triple.get]
  · simpa [cmTargets,ht] using hr.all.length_eq

theorem cmDescend_image (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) :
    (∃ t, cmDescend h.parity hw t = ρ) ↔ ρ ∈ cmTargets x dp b w.descendCM := by
  classical
  have he : Finset.univ.image (cmDescend h.parity hw) =
      (cmTargets x dp b w.descendCM).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro σ hs
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hs
      exact List.mem_toFinset.mpr (mem_cmTargets.mpr (cmDescend_mem h hw t))
    · rw [List.toFinset_card_of_nodup (cmTargets_nodup _ _ _ _),cmTargets_length h hw,
        Finset.card_image_of_injective _ (cmDescend_injective h.parity hw),Finset.card_univ]
  simpa using Finset.ext_iff.mp he ρ

theorem symbol_not_s (ρ : PBP) :
    tailClass ρ ≠ .SS ↔ ρ.paperTailSymbol ≠ some .s := by
  have hn : ρ.paperTailSymbol ≠ some .dot := fun h ↦
    ρ.paperTail_no_dot (List.argmax_mem (f := DRCSymbol.layerOrd) h)
  cases he : ρ.paperTailSymbol with
  | none => simp [tailClass,he]
  | some a => cases a <;> simp_all [tailClass]

/-- Both clauses of Proposition 10.8. The smaller list uses the original
selection after removing the first row. -/
theorem prop_10_8 (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) :
    (∃! t, cmDescend h.parity hw t = ρ) ↔ ρ ∈ bdList dp b w.descendCM ∧
      (x = first dp → ρ.paperTailSymbol ≠ some .s) := by
  rw [← symbol_not_s,← mem_cmTargets,← cmDescend_image h hw]
  exact ⟨ExistsUnique.exists,fun ⟨t,ht⟩ ↦
    ⟨t,ht,fun _ hs ↦ cmDescend_injective h.parity hw (hs.trans ht.symm)⟩⟩

end DualPart.Counting
