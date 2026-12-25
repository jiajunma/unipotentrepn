import CombUnipotent.CountingProof.BDDescent

/-! # Signature, descent and one bit recover a painting (Counting 10.10) -/

namespace DualPart.Counting
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {x : ℕ} {τ σ : PBP}

/-- The argument also handles the one-row endpoint, where the signature
formula using the second BV column is not needed. -/
theorem bd_naive_inj (h : OrbitInput (x :: dp) (bdLabel b))
    (ht : τ ∈ bdList (x :: dp) b w) (hs : σ ∈ bdList (x :: dp) b w)
    (hd : τ.descended.descended = σ.descended.descended)
    (hu : τ.signature = σ.signature) (hb : τ.epsilon = σ.epsilon) : τ = σ := by
  have ht' := bd_tail h ht
  have hs' := bd_tail h hs
  have a := τ.isDescent_descended
  have k := τ.descended.isDescent_descended
  have a' := σ.isDescent_descended
  have k' : σ.descended.IsDescent τ.descended.descended :=
    by rw [hd]; exact σ.descended.isDescent_descended
  obtain ⟨ha,hτ⟩ := mem_bdList.mp ht
  obtain ⟨hc,hσ⟩ := mem_bdList.mp hs
  have ho := ha.trans hc.symm
  obtain ⟨_,e,f⟩ := (mem_atSelection _ _ _ _).mp hτ
  obtain ⟨_,e',f'⟩ := (mem_atSelection _ _ _ _).mp hσ
  rw [shapes_of_ordinary ho] at e f
  have he := e.trans e'.symm
  have hf := f.trans f'.symm
  rcases orthogonal_cases (bd_orthogonal ha) ho with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hm := PBP.twoStep_signature_B h₁ a k (B_bound h₁ hτ)
    rw [hu,he,PBP.twoStep_signature_B h₂ a' k' (B_bound h₂ hσ)] at hm
    exact PBP.double_injective_B h₁ h₂ he hf (B_bound h₁ hτ) a k a' k'
      (ht'.perm hs' (add_left_cancel hm).symm hb)
  · have hm := PBP.twoStep_signature_D h₁ a k
    rw [hu,hf,PBP.twoStep_signature_D h₂ a' k'] at hm
    exact PBP.double_injective_D h₁ h₂ he hf a k a' k'
      (ht'.perm hs' (add_left_cancel hm).symm hb)

theorem bd_double_inj (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b)) (t s : BD (x :: dp) b w)
    (hd : cmDescend (bd_cm_orbit h).parity (bd_cm_selection h hw) (bdDescend h hw t) =
      cmDescend (bd_cm_orbit h).parity (bd_cm_selection h hw) (bdDescend h hw s))
    (hu : t.val.signature = s.val.signature) (hb : t.val.selectedBit = s.val.selectedBit) :
    t = s := by
  rw [double_eq,double_eq] at hd
  rw [bdDescend_bit h hw,bdDescend_bit h hw] at hb
  rw [← (undoHead_preserves h hw t).1,← (undoHead_preserves h hw s).1] at hu
  apply (undoHead h hw).injective
  exact Subtype.ext (bd_naive_inj h (undoHead h hw t).property (undoHead h hw s).property hd hu hb)

theorem bd_empty_inj (h : OrbitInput [] (bdLabel b)) (hw : w ∈ selections [] (bdLabel b))
    (t s : BD [] b w) (hu : t.val.signature = s.val.signature) : t = s := by
  rw [selections_empty,Finset.mem_singleton] at hw
  subst w
  obtain ⟨ha,ht⟩ := mem_bdSpecial.mp t.property
  obtain ⟨hc,hs⟩ := mem_bdSpecial.mp s.property
  have he := empty_depth (h.of_ordinary ha.symm) ht.extended_empty
  have hf := empty_depth (h.of_ordinary hc.symm) hs.extended_empty
  have hi := PBP.empty_signature he
  rw [hu,PBP.empty_signature hf] at hi
  apply Subtype.ext
  apply PBP.empty_eq he hf
  rcases orthogonal_cases (bd_orthogonal ha) (ha.trans hc.symm) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> simp [PBP.tag,h₁,h₂] at hi ⊢
  exact h₁.trans h₂.symm

noncomputable def firstStep (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (t : BD dp b w) : PBP :=
  match dp with
  | [] => t.val.descended
  | _ :: _ => (bdDescend h hw t).val

theorem cor_10_10 (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b)) :
    Function.Injective (fun t : BD dp b w ↦
      (firstStep h hw t,t.val.signature.1,t.val.signature.2,t.val.selectedBit)) := by
  intro t s he
  simp only [Prod.mk.injEq] at he
  have hu := Prod.ext he.2.1 he.2.2.1
  cases dp with
  | nil => exact bd_empty_inj h hw t s hu
  | cons x ds =>
    have h₁ : bdDescend h hw t = bdDescend h hw s := Subtype.ext he.1
    apply bd_double_inj h hw t s _ hu he.2.2.2
    rw [h₁]

end DualPart.Counting
