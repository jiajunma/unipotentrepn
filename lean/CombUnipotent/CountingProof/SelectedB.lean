import CombUnipotent.CountingProof.SwapBTail
import CombUnipotent.CountingProof.OrthogonalSignatures

/-! # The full recurrence of Proposition 10.11 for B -/

namespace DualPart

open SignatureCounts

variable {dp : DualPart} {γ : RootType} {w v : PPSet}

theorem classified_perm (e : Paintings dp γ w ≃ Paintings dp γ v)
    (s : ∀ τ, (e τ).val.signature = τ.val.signature)
    (t : ∀ τ, tailClass (e τ).val = tailClass τ.val) (c : TailClass) :
    ((classify (atSelection dp γ v)).get c).Perm ((classify (atSelection dp γ w)).get c) := by
  apply List.perm_iff_count.mpr
  intro u
  change coeff _ u = coeff _ u
  rw [tail_coeff,tail_coeff,← Fintype.card_subtype,← Fintype.card_subtype]
  symm
  exact Fintype.card_congr (e.subtypeEquiv (fun τ ↦ by simp only [s,t]))

theorem classified_B (hb : γ = .Bplus ∨ γ = .Bminus) (dp : DualPart) (w : PPSet)
    (c : TailClass) :
    ((classify (atSelection dp γ w)).get c).Perm ((classify (atSelection dp γ ∅)).get c) :=
  classified_perm (pairShiftB hb dp w) (pairShiftB_signature hb) (pairShiftB_class hb) c

theorem byTail_B_perm (dp : DualPart) (w : PPSet) (c : TailClass) :
    ((byTail dp true w).get c).Perm ((byTail dp true ∅).get c) := by
  have h := (classified_B (γ := .Bplus) (Or.inl rfl) dp w c).append
    (classified_B (γ := .Bminus) (Or.inr rfl) dp w c)
  simpa only [byTail,↓reduceIte,classify_get,List.filter_append,List.map_append] using h

/-- Equality of the three signature distributions with multiplicity, for
every primitive selection and every B input of good parity. -/
theorem prop_10_11_all_B (h : OrbitInput dp .Bplus) (w : PPSet) (c : TailClass) :
    ((byTail dp true w).get c).Perm ((recurse true dp).get c) := by
  apply (byTail_B_perm dp w c).trans
  rw [byTail_eq,← part_terms]
  exact bd_recovers (b := true) h c

theorem checkRecurrence_B (h : OrbitInput dp .Bplus) : checkRecurrence dp true = true := by
  rw [checkRecurrence_iff,h.regular]
  exact fun w _ c u ↦ (prop_10_11_all_B h w c).count_eq u

end DualPart
