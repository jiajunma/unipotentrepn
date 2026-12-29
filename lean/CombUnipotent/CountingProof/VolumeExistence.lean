import CombUnipotent.CountingProof.SplitStandard

/-! # Existence of normalized orientations for Counting §6.1

Normalize a nonempty real orthogonal basis by scaling one vector over
the complex numbers. In D* choose paired vectors in the specified order.
The empty list already has norm one.
-/

noncomputable section

namespace BMSZ.Counting.Standard
open BMSZ.Orbit BMSZ.Analysis Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {s : Kind} {m : ℕ}

namespace Volume
open Orientation

omit [FiniteDimensional ℂ V] in
theorem normalized (C : ClassicalSpace V) (b : Basis (Fin m) ℂ V) :
    ∃ v : Fin m → V, top (gram C v) = 1 := by
  rcases m with _ | m
  · exact ⟨b, by simp [top]⟩
  have hg : gram C b = LinearMap.BilinForm.toMatrix b C.B := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have h : top (gram C b) ≠ 0 := by
    rw [reverse_factor, hg]
    exact mul_ne_zero (by simp)
      ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp C.nondegenerate)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (top (gram C b))⁻¹ (n := 2) (by decide)
  refine ⟨Function.update (⇑b) 0 (a • b 0), ?_⟩
  rw [gram_change C b, b.det.map_update_smul, Function.update_eq_self,
    b.det_self, smul_eq_mul, mul_one, ← pow_two, ha, mul_inv_cancel₀ h]

/-- Interleaving, with the vector carrying the factor i first in each pair. -/
def slot {n : ℕ} : Fin n ⊕ Fin n → Fin (2*n)
  | .inl i => ⟨2 * i.val, by omega⟩
  | .inr i => ⟨2 * i.val + 1, by omega⟩

theorem slot_bijective (n : ℕ) : Function.Bijective (slot (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (i|i) (j|j) h <;> simp [slot, Fin.ext_iff] at h ⊢ <;> omega
  · simp
    omega

def interleave (n : ℕ) := Equiv.ofBijective slot (slot_bijective n)

omit [FiniteDimensional ℂ V] in
theorem paired_list (C : ClassicalSpace V) {n : ℕ} (u : Fin n → V) :
    PairedList C.J (pairedVectors C u ∘ (interleave n).symm) := by
  refine ⟨even_two_mul _, fun i hi ↦ ?_⟩
  let j : Fin n := ⟨i, by omega⟩
  have hl : interleave n (.inl j) = ⟨2 * i, by omega⟩ := rfl
  have hr : interleave n (.inr j) = ⟨2 * i + 1, hi⟩ := rfl
  refine ⟨u j, ?_, ?_⟩
  · rw [← hl, Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  · rw [← hr, Function.comp_apply, Equiv.symm_apply_apply]
    rfl

theorem exists_of_basis (A : FormSpace s V) (b : Basis (Fin m) ℂ V) :
    Nonempty (Volume A m) := by
  by_cases hs : s = .Dstar
  · subst s
    have he : A.space.ε = 1 := rfl
    have hd : A.space.d = -1 := rfl
    have hv : finrank ℂ V = m := by simpa using Module.finrank_eq_card_basis b
    have hr := A.space.gradingSignature_sum
    have hk := A.space.gradingSignature_eq_of_d_neg hd
    let n := A.space.gradingSignature.1
    have hn : finrank ℂ V = 2*n := by omega
    have hm : m = 2*n := hv.symm.trans hn
    clear hv
    subst m
    obtain ⟨u, hu⟩ := Paired.exists_of_dim he hd hn
    have h := hu.normalized (interleave n).symm
    obtain ⟨c, hc⟩ := basis_of_unit b h
    exact ⟨⟨c, by rwa [hc], fun _ ↦ by rw [hc]; exact paired_list _ _⟩⟩
  · obtain ⟨v, hv⟩ := normalized A.space b
    obtain ⟨c, hc⟩ := basis_of_unit b hv
    exact ⟨⟨c, by rwa [hc], fun h ↦ (hs h).elim⟩⟩

end Volume

/-- Extend the given pair, without changing the bilinear form or J. -/
def FormSpace.orient (A : FormSpace s V) : ClassicalData s V where
  toFormSpace := A
  orientation _ := ⟨finrank ℂ V,
    Classical.choice (Volume.exists_of_basis A (Module.finBasis ℂ V))⟩

end BMSZ.Counting.Standard
