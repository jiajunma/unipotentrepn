import CombUnipotent.Theory.FineExteriorGenuine

/-! # The compact weights of the genuine types have entries ±1/2 -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

open BMSZ.Orbit
open GoodUnitary (Slots)
open GLUnitary (standard block signDet Piece realCharacter)
open Matrix TypeA
variable {b : DualPart} {hb : b.SortedGE} {I : Type} [LinearOrder I] [Fintype I]

variable {H K : Type} [Group H] [Group K] {e : I ≃ Slots b} {r : H →* K}
    {ρ : K →* Matrix I I ℂ} {χ : K →* ℂ}

open Set (powersetCard)
open Set.powersetCard
open scoped ComplexConjugate
variable {d : ℕ}

/-- The diagonal of a single circle of the compact torus. -/
def circle (i : I) (u : ℂ) : Matrix I I ℂ :=
  Matrix.diagonal fun j ↦ if j = i then u else 1

theorem circle_det (i : I) (u : ℂ) : (circle i u).det = u := by
  rw [circle,Matrix.det_diagonal,Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

omit [Fintype I] in
private theorem circle_minor (i : I) (u : ℂ) (t : powersetCard I d) :
    ((circle i u).submatrix (ofFinEmbEquiv.symm t) (ofFinEmbEquiv.symm t)).det =
      if i ∈ t.val then u else 1 := by
  rw [circle,Matrix.submatrix_diagonal _ _ (ofFinEmbEquiv.symm t).injective,Matrix.det_diagonal]
  split
  next hi =>
    obtain ⟨k,hk⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem t i).mpr hi
    rw [Finset.prod_eq_single k]
    · simp [hk]
    · intro j _ hj
      have hji : ofFinEmbEquiv.symm t j ≠ i :=
        fun h ↦ hj ((ofFinEmbEquiv.symm t).injective (h.trans hk.symm))
      simp [hji]
    · simp
  next hi =>
    apply Finset.prod_eq_one
    intro k _
    have hk : ofFinEmbEquiv.symm t k ≠ i :=
      fun he ↦ hi ((mem_range_ofFinEmbEquiv_symm_iff_mem t i).mp ⟨k,he⟩)
    simp [hk]

/-- For the positive half-determinant twist, use the conjugate exterior
power. Each coordinate in the selected wedge then has weight minus
one half, and each other coordinate has weight plus one half. -/
theorem genuine_weight (hs : Half ρ χ) (k : K) (i : I) (u : ℂ) (hu : u * conj u = 1)
    (hk : ρ k = circle i u) (t : powersetCard I d) :
    twisted (conjugate ρ) χ d k (Pi.single t 1) =
      (if i ∈ t.val then (χ k)⁻¹ else χ k) • Pi.single t 1 := by
  have hconj : conjugate ρ k = circle i (conj u) := by
    ext j l
    change conj (ρ k j l) = _
    rw [hk]
    simp [circle,Matrix.diagonal_apply]
    split_ifs <;> simp
  ext s
  rw [minor,hconj,Pi.smul_apply]
  by_cases h : s = t
  · subst s
    rw [circle_minor,Pi.single_eq_same,smul_eq_mul,mul_one]
    split
    · have hsq := hs k
      rw [hk,circle_det] at hsq
      apply eq_inv_of_mul_eq_one_left
      rw [mul_right_comm,← pow_two,hsq,hu]
    · exact mul_one _
  · rw [Pi.single_eq_of_ne h,smul_zero]
    obtain ⟨j,hj,hjt⟩ := (exists_mem_notMem_iff_ne s t).mp h
    obtain ⟨l,rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mpr hj
    apply mul_eq_zero_of_right
    apply Matrix.det_eq_zero_of_row_eq_zero l
    intro m
    rw [Matrix.submatrix_apply,circle]
    apply Matrix.diagonal_apply_ne
    intro he
    exact hjt ((mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨m,he.symm⟩)

end BMSZ.Theory.FineExterior
