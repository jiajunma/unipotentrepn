import CombUnipotent.Theory.FineExteriorBlocks

/-! # Single-coordinate sign reversals detect exterior weights -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

open Set (powersetCard)
open Set.powersetCard

variable {I K : Type} [LinearOrder I] [Fintype I] {d : ℕ} [Group K]
    (ρ : K →* Matrix I I ℂ) (χ : K →* ℂ)

/-- A diagonal orthogonal matrix changing the sign of one basis vector. -/
def flip (i : I) : Matrix I I ℂ :=
  Matrix.diagonal fun j ↦ if j = i then -1 else 1

omit [Fintype I] in
theorem flip_minor (i : I) (t : powersetCard I d) :
    ((flip i).submatrix (ofFinEmbEquiv.symm t) (ofFinEmbEquiv.symm t)).det =
      if i ∈ t.val then -1 else 1 := by
  rw [flip,Matrix.submatrix_diagonal _ _ (ofFinEmbEquiv.symm t).injective,Matrix.det_diagonal]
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

/-- Sign reversals act diagonally with distinct subset weights. -/
theorem flip_vector (i : I) (k : K) (hk : ρ k = flip i) (t : powersetCard I d) :
    twisted ρ χ d k (Pi.single t 1) =
      (χ k * if i ∈ t.val then -1 else 1) • Pi.single t 1 := by
  ext s
  rw [minor,hk,Pi.smul_apply]
  by_cases h : s = t
  · subst s
    rw [flip_minor,Pi.single_eq_same,smul_eq_mul,mul_one]
  · rw [Pi.single_eq_of_ne h,smul_zero]
    obtain ⟨j,hj,hjt⟩ := (exists_mem_notMem_iff_ne s t).mp h
    obtain ⟨l,rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mpr hj
    apply mul_eq_zero_of_right
    apply Matrix.det_eq_zero_of_row_eq_zero l
    intro m
    rw [Matrix.submatrix_apply,flip]
    apply Matrix.diagonal_apply_ne
    intro he
    exact hjt ((mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨m,he.symm⟩)

variable {J : Type} [LinearOrder J] [Fintype J] (a : I → J) (ε : J → Bool)

/-- The selected basis vector transforms under every block matrix by
the prescribed character, before passing to dual functionals. -/
theorem selected_vector (k : K) (hk : Block a (ρ k)) (s : powersetCard I d)
    (hs : s.val = selected a ε) :
    twisted ρ χ d k (Pi.single s 1) =
      (χ k * blockSign a ε (ρ k)) • Pi.single s 1 := by
  ext t
  rw [minor,Pi.smul_apply]
  by_cases h : t = s
  · subst t
    rw [selected_minor a ε _ hk s hs,Pi.single_eq_same,smul_eq_mul,mul_one]
  · rw [selected_column a ε _ hk s t hs h,Pi.single_eq_of_ne h,smul_zero,mul_zero]

omit [Fintype I] [LinearOrder J] [Fintype J] in
theorem flip_block (i : I) : Block a (flip i) := by
  intro u v huv
  exact Matrix.diagonal_apply_ne _ (fun he ↦ huv (congrArg a he))

theorem flip_blockSign (i : I) :
    blockSign a ε (flip i) = if i ∈ selected a ε then -1 else 1 := by
  let s : powersetCard I (selected a ε).card := ⟨selected a ε,rfl⟩
  rw [← selected_minor a ε _ (flip_block a i) s rfl,flip_minor]

end BMSZ.Theory.FineExterior
