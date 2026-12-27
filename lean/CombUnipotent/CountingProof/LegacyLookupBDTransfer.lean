import CombUnipotent.CountingProof.LegacyLookupBD

/-! # Transfer of the double descent record through the inner dictionary -/

noncomputable section
namespace DualPart.Counting.LegacyLookupBD
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {x y : ℕ} {τ σ ρ : PBP}

theorem recover_label (ht : τ ∈ bdList dp b w) (hs : σ ∈ bdList dp b ∅)
    (hp : σ.paperTailSymbols.Perm τ.paperTailSymbols)
    (hi : σ.descended.descended.γ = τ.descended.descended.γ) : σ.γ = τ.γ := by
  obtain ⟨ht,hτ⟩ := mem_bdList.mp ht
  obtain ⟨hs,hσ⟩ := mem_bdList.mp hs
  rcases orthogonal_cases (bd_orthogonal hs) (hs.trans ht.symm) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have a := (PBP.boundary_recover h₁ (B_bound h₁ hσ) σ.isDescent_descended
      σ.descended.isDescent_descended).2
    have d := (PBP.boundary_recover h₂ (B_bound h₂ hτ) τ.isDescent_descended
      τ.descended.isDescent_descended).2
    rw [a,d, PBP.extraB_eq h₁ h₂ hp, hi]
  exact h₁.trans h₂.symm

/-- Restore the same outer record over a different inner painting. At a
tie of the second and third rows the image test uses the inner class. -/
theorem transfer (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (ht : τ ∈ bdList (x :: y :: dp) b w) (hn : 0 ∉ w)
    (hr : ρ ∈ bdList dp b ∅) (hg : ρ.γ = τ.descended.descended.γ)
    (hs : ρ.signature = τ.descended.descended.signature)
    (hc : tailClass ρ = tailClass τ.descended.descended) :
    ∃ σ ∈ bdList (x :: y :: dp) b ∅, σ.γ = τ.γ ∧ σ.descended.descended = ρ ∧
      σ.signature = τ.signature ∧ σ.paperTailSymbols.Perm τ.paperTailSymbols ∧
      σ.epsilon = τ.epsilon := by
  have h₀ : ∅ ∈ selections (x :: y :: dp) (bdLabel b) := by simp [selections]
  have hn₀ : 0 ∉ (∅ : PPSet) := by simp
  have hτ := bd_tail h ht
  have ha := τ.isDescent_descended
  have hk := τ.descended.isDescent_descended
  have hu := hτ.mem_tail
  rw [(bd_numbers h hn ht ha hk).1] at hu
  obtain ⟨σ,⟨hm,hk',hu',hd⟩,_⟩ := (record_inverse h h₀ hn₀ (ρ := ρ)).mpr
    ⟨hu, by simpa [PPSet.descendCM] using hr, by
      rw [hc]
      exact tie_image h hn ht ha hk⟩
  have hσ := bd_tail h hm
  have hp := hσ.perm_of_class hτ hk' hu'
  refine ⟨σ,hm,recover_label ht hm hp (by rw [hd,hg]),hd,?_,hp,
    ((hσ.perm_iff hτ).mp hp).2⟩
  rw [(bd_numbers h hn₀ hm σ.isDescent_descended σ.descended.isDescent_descended).2,
    (bd_numbers h hn ht ha hk).2, hu', hd]
  simp only [combined, hs]

theorem undoHead_label (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (t : BD dp b w) : (undoHead h hw t).val.γ = t.val.γ :=
  (undoBD (h.of_ordinary t.ordinary_eq.symm).parity
    (by rw [selections_of_ordinary t.ordinary_eq]; exact hw)
    (bd_orthogonal t.ordinary_eq) t.paint).property.1

/-- The recursive C or M step carries the tagged second descent, its
ordered signature and its tail class. -/
def Preserves (h : OrbitInput dp (cmLabel b)) (hw : w ∈ selections dp (cmLabel b))
    (e : Paintings dp (cmLabel b) w ≃ Paintings dp (cmLabel b) ∅) : Prop :=
  ∀ t, let a := cmDescend h.parity hw t
       let z := cmDescend h.parity (w := ∅) (by simp [selections]) (e t)
       z.γ = a.γ ∧ z.signature = a.signature ∧ tailClass z = tailClass a

theorem bit_special (h : OrbitInput (x :: dp) (bdLabel b))
    (t : BD (x :: dp) b ∅) : bit b t.val = t.val.epsilon := by
  have hw : ∅ ∈ selections (x :: dp) (bdLabel b) := by simp [selections]
  rw [bit_eq h,bdDescend_bit h hw,undoHead_of_absent h hw (by simp)]

theorem down_special (h : OrbitInput (x :: dp) (bdLabel b))
    (t : Source (x :: dp) b ∅) :
    (down h (w := ∅) (by simp [selections]) t).val = t.val.descended :=
  bdDescend_of_absent h _ (by simp) (tagged t)

theorem matched_pair (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b))
    (e : Paintings (y :: dp) (cmLabel b) w ≃ Paintings (y :: dp) (cmLabel b) ∅)
    (he : Preserves (bd_cm_orbit h) (bd_cm_selection h hw) e)
    (t : Source (x :: y :: dp) b w) :
    ∃ s : Source (x :: y :: dp) b ∅, specialKey h s = request h hw e t ∧
      s.val.signature = t.val.signature ∧ s.val.selectedTail.Perm t.val.selectedTail := by
  let a := undoHead h hw (tagged t)
  let r := e (down h hw t)
  have h₀ : ∅ ∈ selections (y :: dp) (cmLabel b) := by simp [selections]
  have hr := (cmDescend_mem (bd_cm_orbit h) h₀ r).1
  have hm := he (down h hw t)
  dsimp only [down] at hm
  rw [double_eq h hw, cmDescend_of_absent (bd_cm_orbit h).parity h₀ (by simp)] at hm
  rw [cmDescend_of_absent (bd_cm_orbit h).parity h₀ (by simp)] at hr
  obtain ⟨σ,hσ,hg,hd,hs,hp,hε⟩ :=
    transfer h a.property (Finset.notMem_erase _ _)
      (ρ := r.val.descended) (by simpa [PPSet.descendCM] using hr) hm.1 hm.2.1 hm.2.2
  have hg' : σ.γ = bdLabel b :=
    hg.trans ((undoHead_label h hw (tagged t)).trans t.property.1)
  have hσ' := (mem_bdList.mp hσ).2
  rw [hg'] at hσ'
  let s : Source (x :: y :: dp) b ∅ := ⟨σ, (mem_atSelection _ _ _ _).mp hσ'⟩
  have hdown : down h (w := ∅) (by simp [selections]) s = r := by
    apply cmDescend_injective (bd_cm_orbit h).parity h₀
    rw [cmDescend_of_absent (bd_cm_orbit h).parity h₀ (by simp), cmDescend_of_absent (bd_cm_orbit h).parity h₀ (by simp), down_special]
    exact hd
  have hsig : s.val.signature = t.val.signature :=
    hs.trans (undoHead_preserves h hw (tagged t)).1
  have hbit : bit b s.val = bit b t.val :=
    (bit_special h (tagged s)).trans
      (hε.trans ((bdDescend_bit h hw (tagged t)).symm.trans (bit_eq h (tagged t)).symm))
  refine ⟨s,?_,hsig,?_⟩
  · simp only [specialKey, request, Equiv.refl_apply, key, hdown, hsig, hbit, r]
  · change σ.selectedTail.Perm (tagged t).val.selectedTail
    rw [bd_word h (by simp) hσ, bdDescend_tail h hw]
    exact hp

theorem matched (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b))
    (e : Paintings dp (cmLabel b) w ≃ Paintings dp (cmLabel b) ∅)
    (he : Preserves (bd_cm_orbit h) (bd_cm_selection h hw) e)
    (t : Source (x :: dp) b w) :
    ∃ s : Source (x :: dp) b ∅, specialKey h s = request h hw e t ∧
      s.val.signature = t.val.signature ∧ s.val.selectedTail.Perm t.val.selectedTail := by
  cases dp with
  | cons y dp => exact matched_pair h hw e he t
  | nil =>
    have hz := bd_cm_selection h hw
    rw [selections_empty, Finset.mem_singleton] at hz
    subst w
    have hz (u : Paintings [] (cmLabel b) ∅) : u.val.depth = 0 := by
      apply empty_depth (bd_cm_orbit h) (wp := ∅)
      exact (mem_extended _ _ _ _).mpr ⟨by simp [PPSet.IsPrimitiveFor, PPSet.HasPair],
        u.property⟩
    have hi (u : Paintings [] (cmLabel b) ∅) : e u = u :=
      Subtype.ext (PBP.empty_eq (hz _) (hz _) ((e u).property.1.trans u.property.1.symm))
    exact ⟨t, by simp [specialKey, request, hi],rfl,List.Perm.refl _⟩

theorem lookup_unique (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b))
    (e : Paintings dp (cmLabel b) w ≃ Paintings dp (cmLabel b) ∅)
    (he : Preserves (bd_cm_orbit h) (bd_cm_selection h hw) e)
    (t : Source (x :: dp) b w) :
    ∃! s, specialKey h s = request h hw e t := by
  obtain ⟨s,hs,_⟩ := matched h hw e he t
  exact ⟨s,hs,fun _ hu ↦ specialKey_injective h (hu.trans hs.symm)⟩

end DualPart.Counting.LegacyLookupBD
