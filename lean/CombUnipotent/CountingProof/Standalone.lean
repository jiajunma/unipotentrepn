import CombUnipotent.CountingProof.Independence
import CombUnipotent.MYD.CycleNonzero

/-! # The unweighted count and the inputs of the lifting algorithm

The historical count takes a single B tag, and does not include the
primitive decoration. These are the exact factors needed for comparison
with both enumerations. -/

namespace DualPart

variable {dp : DualPart} {γ : RootType} {w : PPSet}

private theorem singleTag (h : OrbitInput dp .Bplus) :
    Fintype.card (Paintings dp .Bplus ∅) = countPBP dp .Bplus := by
  have hb := length_computeAll_B dp h.sorted
    (fun r hr ↦ Nat.even_iff.mpr (h.row_mod r hr)) h.positive
  rw [length_computeAll,length_computeAll] at hb
  have he : Fintype.card (Paintings dp .Bplus ∅) = Fintype.card (Paintings dp .Bminus ∅) :=
    card_Bplus_eq_Bminus _ _
  change Fintype.card (Paintings dp .Bplus ∅) * 2 ^ (primitivePairs dp .Bplus).card +
    Fintype.card (Paintings dp .Bminus ∅) * 2 ^ (primitivePairs dp .Bplus).card = _ at hb
  rw [← he,← add_mul] at hb
  have ht := Nat.eq_of_mul_eq_mul_right (by positivity) hb
  change _ = tripleSum (countPBP_B dp) / 2
  omega

theorem countPBP_special (h : OrbitInput dp γ) :
    Fintype.card (Paintings dp γ ∅) = countPBP dp γ := by
  cases γ with
  | Bplus => exact singleTag h
  | Bminus =>
    exact (card_Bplus_eq_Bminus _ _).symm.trans
      (singleTag ⟨h.sorted,h.positive,h.parity,by simp,by simp⟩)
  | D =>
    have ht := length_computeAll_D dp h.sorted (fun r hr ↦ Nat.odd_iff.mpr (h.row_mod r hr))
    rw [length_computeAll] at ht
    exact Nat.eq_of_mul_eq_mul_right (by positivity) ht
  | C =>
    have hn : dp ≠ [] := by
      intro he
      have := h.length_C rfl
      simp [he] at this
    have ht := length_computeAll_C dp h.sorted (fun r hr ↦ Nat.odd_iff.mpr (h.row_mod r hr)) hn
    rw [length_computeAll] at ht
    exact Nat.eq_of_mul_eq_mul_right (by positivity) ht
  | M =>
    have ht := length_computeAll_M dp h.sorted
      (fun r hr ↦ Nat.even_iff.mpr (h.row_mod r hr)) h.positive
    rw [length_computeAll] at ht
    exact Nat.eq_of_mul_eq_mul_right (by positivity) ht

theorem countPBP_exact (h : OrbitInput dp γ) (hw : w ∈ selections dp γ) :
    (atSelection dp γ w).length = countPBP dp γ :=
  (length_atSelection dp γ w).trans
    ((Fintype.card_congr (toSpecial h.parity hw)).trans (countPBP_special h))

theorem countPBP_decorated (h : OrbitInput dp γ) :
    (family dp γ).length = countPBP dp γ * 2 ^ (primitivePairs dp γ).card ∧
    (computeAll dp γ).length = countPBP dp γ * 2 ^ (primitivePairs dp γ).card := by
  rw [length_family_eq h.parity,length_extended,length_computeAll,← countPBP_special h]
  exact ⟨rfl,rfl⟩

theorem countPBP_nonempty (h : OrbitInput dp γ) :
    ((computeAll dp γ).filter fun z ↦ z.2.2.getD [] != []).length =
      countPBP dp γ * 2 ^ (primitivePairs dp γ).card := by
  rw [List.filter_eq_self.mpr, (countPBP_decorated h).2]
  rintro ⟨τ,wp,a⟩ hz
  obtain ⟨L,rfl,hn,_⟩ := computeAll_nonzero h hz
  simpa using hn

end DualPart
