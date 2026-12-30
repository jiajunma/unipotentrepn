import CombUnipotent.Analytic.UnitarySignatureCriterion

/-! # Signatures before and after removal of the doubled part -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_any_family_signature {ι : Type} [Fintype ι] (D : ι → ℕ) (xs : DualPart) (hc :
    ChainColumns D xs) (z : Signs) :
    (∃ σ : ι → Bool, chainSignature D σ = z) ↔ z.1+z.2 = xs.sum ∧ Int.natAbs ((z.1:ℤ)-z.2) ≤
      (oddChains D).card := by
  rw [unitary_signature_iff, uj_column_size D xs hc]

theorem uj_odd_zero_iff {ι : Type} [Fintype ι] (D : ι → ℕ) :
    (oddChains D).card = 0 ↔ ∀ i, D i%2=0 := by
  rw [Finset.card_eq_zero]
  constructor
  · intro h i
    by_contra hn
    have hm : i ∈ oddChains D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [h] at hm
    exact Finset.notMem_empty i hm
  · intro h
    ext i
    simp [oddChains, h i]

theorem uj_selected_chains {xs : DualPart} (hs : xs.SortedGE) (z : Signs) (ht : z.1+z.2 = xs.sum)
    (h : Int.natAbs ((z.1:ℤ)-z.2) ≤ (oddChains (fun i : Fin (first xs) ↦ width xs i.val)).card) :
    ∃ σ : Fin (first xs) → Bool, chainSignature (fun i : Fin (first xs) ↦ width xs i.val) σ = z
      ∧ (2:ℤ)*↑((oddChains (fun i : Fin (first xs) ↦ width xs i.val)).filter fun i ↦ σ i =
      true).card = (↑(oddChains (fun i : Fin (first xs) ↦ width xs i.val)).card : ℤ) +
      ((z.1:ℤ)-z.2) := by
  have e : z.1+z.2 = ∑ i : Fin (first xs), width xs i.val := ht.trans (uj_width_total hs).symm
  obtain ⟨σ,hσ⟩ := (unitary_signature_iff (fun i : Fin (first xs) ↦ width xs i.val) z).mpr ⟨e,h⟩
  exact ⟨σ,hσ,(uj_signed_odd_selection _ σ z e).mp hσ⟩

theorem uj_signature_from_diagram {xs : DualPart} (hs : xs.SortedGE) (z : Signs) :
    (∃ σ, chainSignature (fun i : Fin (first xs) ↦ (diagram xs hs).rowLen i.val) σ = z) ↔
      z.1+z.2 = xs.sum ∧ Int.natAbs ((z.1:ℤ)-z.2) ≤ (oddChains (fun i : Fin (first xs) ↦ width
      xs i.val)).card := by
  simp only [row_diagram]
  rw [unitary_signature_iff, uj_width_total hs]

theorem uj_slot_count_width {xs : DualPart} (hs : xs.SortedGE) (z : Signs) (ht : z.1+z.2 = xs.sum)
    :
    (∃ σ, chainSignature (fun i : Fin (first xs) ↦ width xs i.val) σ = z) ↔ (∑ i : Fin (first
      xs), width xs i.val / 2) ≤ min z.1 z.2 := by
  rw [unitary_signature_iff]
  have e : z.1+z.2 = ∑ i : Fin (first xs), width xs i.val := ht.trans (uj_width_total hs).symm
  exact (and_iff_right e).trans (uj_signature_lower_bound _ z e)

theorem uj_split_odd_count (xs : DualPart) (p : ℕ) (g b : DualPart) (h : BMSZ.TypeA.Split xs p g b)
    (hs : xs.SortedGE) :
    (oddChains (fun i : Fin (first xs) ↦ width xs i.val)).card = (oddChains (fun i : Fin (first
      g) ↦ width g i.val)).card := by
  have hf := uj_split_first xs p g b h
  rw [← uj_padded_odd_chains h.sortedG (first xs) hf]
  unfold oddChains
  simp only [uj_split_odd_length xs p g b h]

theorem uj_split_same_support (xs : DualPart) (p : ℕ) (g b : DualPart) (h : BMSZ.TypeA.Split xs p g
    b) (hs : xs.SortedGE) (z : Signs) (ht : z.1+z.2 = xs.sum) :
    (∃ σ, chainSignature (fun i : Fin (first xs) ↦ width xs i.val) σ = z) ↔ (b.sum ≤ z.1 ∧ b.sum
      ≤ z.2 ∧ (∃ σ, chainSignature (fun i : Fin (first g) ↦ width g i.val) σ = (z.1-b.sum,
      z.2-b.sum))) := by
  have he : (oddChains (fun i : Fin (first xs) ↦ width xs i.val)).card =
      (oddChains (fun i : Fin (first g) ↦ width g i.val)).card := by
    have hf := uj_split_first xs p g b h
    rw [← uj_padded_odd_chains h.sortedG (first xs) hf]
    unfold oddChains
    simp only [uj_split_odd_length xs p g b h]
  rw [unitary_signature_iff, unitary_signature_iff, uj_width_total hs, uj_width_total h.sortedG, he]
  rw [and_iff_right ht]
  exact uj_signature_descends z _ g.sum b.sum (ht.trans h.total) (uj_odd_width_total h.sortedG)

theorem uj_width_signature_bounds {xs : DualPart} (hs : xs.SortedGE) (σ : Fin (first xs) → Bool) :
    (∑ i : Fin (first xs), width xs i.val / 2) ≤ min (chainSignature (fun i : Fin (first xs) ↦
      width xs i.val) σ).1 (chainSignature (fun i : Fin (first xs) ↦ width xs i.val) σ).2 := by
  have e := uj_signature_total (fun i : Fin (first xs) ↦ width xs i.val) σ
  exact (uj_signature_lower_bound _ _ e).mp
    ((unitary_signature_iff (fun i : Fin (first xs) ↦ width xs i.val)
      (chainSignature (fun i : Fin (first xs) ↦ width xs i.val) σ)).mp ⟨σ, rfl⟩).2

theorem uj_width_signature_iff {xs : DualPart} (hs : xs.SortedGE) (z : Signs) :
    (∃ σ, chainSignature (fun i : Fin (first xs) ↦ width xs i.val) σ = z) ↔ z.1+z.2 = xs.sum ∧
      Int.natAbs ((z.1:ℤ)-z.2) ≤ (oddChains (fun i : Fin (first xs) ↦ width xs i.val)).card := by
  rw [unitary_signature_iff]
  rw [uj_width_total hs]

theorem uj_zero_signature {ι : Type} [Fintype ι] (D : ι → ℕ) (h : ∀ i, D i = 0) (σ : ι → Bool) :
    chainSignature D σ = (0,0) := by
  have hh := uj_signature_total D σ
  simp only [h, Finset.sum_const_zero] at hh
  exact Prod.ext (show (chainSignature D σ).1 = 0 by omega) (show (chainSignature D σ).2 = 0 by omega)

end BMSZ.Counting.Analytic
