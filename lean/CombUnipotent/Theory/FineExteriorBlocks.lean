import CombUnipotent.Theory.FineExteriorAction

/-! # The selected exterior minor of a block diagonal matrix -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

open Set (powersetCard)
open Set.powersetCard

variable {I J : Type} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
    {d : ℕ} (a : I → J) (ε : J → Bool)

/-- Use the whole of each block carrying the sign character. -/
def selected : Finset I := Finset.univ.filter fun i ↦ ε (a i)

omit [LinearOrder I] in
/-- The degree of the exterior power is the sum of the signed block sizes. -/
theorem selected_card : (selected a ε).card =
    ∑ j, if ε j then Fintype.card {i // a i = j} else 0 := by
  unfold selected
  rw [Finset.card_filter,← Fintype.sum_fiberwise' a (fun j ↦ if ε j then (1 : ℕ) else 0)]
  apply Finset.sum_congr rfl
  intro j _
  cases h : ε j <;> simp

/-- Product of determinants on sign blocks. -/
def blockSign (M : Matrix I I ℂ) : ℂ :=
  ∏ j, if ε j then (M.toSquareBlock a j).det else 1

/-- No off-block entries. This also allows empty blocks. -/
def Block (M : Matrix I I ℂ) : Prop := ∀ i k, a i ≠ a k → M i k = 0

private theorem block_det (M : Matrix I I ℂ) (h : Block a M) :
    M.det = ∏ j, (M.toSquareBlock a j).det := by
  have ht : M.BlockTriangular a := fun i k hik ↦ h i k (ne_of_lt hik).symm
  rw [Matrix.BlockTriangular.det ht]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro j _ hj
  have : IsEmpty {i // a i = j} :=
    ⟨fun i ↦ hj (Finset.mem_image.mpr ⟨i.val,Finset.mem_univ _,i.property⟩)⟩
  exact Matrix.det_isEmpty

omit [LinearOrder I] [LinearOrder J] [Fintype J] in
private theorem in_selected {s : powersetCard I d} (hs : s.val = selected a ε) (i : I) :
    i ∈ s ↔ ε (a i) = true := by
  rw [← mem_coe_iff,hs]
  simp [selected]

omit [LinearOrder J] [Fintype J] in
private theorem entry_selected {s : powersetCard I d} (hs : s.val = selected a ε) (i : Fin d) :
    ε (a (ofFinEmbEquiv.symm s i)) = true := by
  rw [← in_selected a ε hs,← mem_range_ofFinEmbEquiv_symm_iff_mem]
  exact ⟨i,rfl⟩

/-- The principal minor of the selected subset equals the inducing
character, including the determinant of an empty matrix. -/
theorem selected_minor (M : Matrix I I ℂ) (h : Block a M)
    (s : powersetCard I d) (hs : s.val = selected a ε) :
    (M.submatrix (ofFinEmbEquiv.symm s) (ofFinEmbEquiv.symm s)).det = blockSign a ε M := by
  let e := ofFinEmbEquiv.symm s
  let b := a ∘ e
  have hb : Block b (M.submatrix e e) := fun i k ↦ h (e i) (e k)
  rw [block_det b _ hb,blockSign]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : ε j = true
  · rw [ite_eq_left hj]
    let f : {i // b i = j} → {k // a k = j} := fun i ↦ ⟨e i.val,i.property⟩
    have hf : Function.Bijective f := by
      constructor
      · intro i k hik
        have hv := congrArg Subtype.val hik
        exact Subtype.ext (e.injective hv)
      · intro k
        have hk : k.val ∈ s := (in_selected a ε hs k.val).mpr (by rw [k.property,hj])
        obtain ⟨i,hi⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mpr hk
        have hbi : b i = j := congrArg a hi |>.trans k.property
        exact ⟨⟨i,hbi⟩,Subtype.ext hi⟩
    exact Matrix.det_submatrix_equiv_self (Equiv.ofBijective f hf) (M.toSquareBlock a j)
  · rw [ite_eq_right hj]
    have : IsEmpty {i // b i = j} := ⟨fun i ↦ hj (i.property ▸ entry_selected a ε hs i.val)⟩
    exact Matrix.det_isEmpty

omit [LinearOrder J] [Fintype J] in
/-- A different input column subset of the same size has a zero column
on restriction to the selected rows. -/
theorem selected_row (M : Matrix I I ℂ) (h : Block a M)
    (s t : powersetCard I d) (hs : s.val = selected a ε) (ht : t ≠ s) :
    (M.submatrix (ofFinEmbEquiv.symm s) (ofFinEmbEquiv.symm t)).det = 0 := by
  obtain ⟨k,hk,hks⟩ := (exists_mem_notMem_iff_ne t s).mp ht
  obtain ⟨j,rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mpr hk
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  apply h
  intro e
  exact hks ((in_selected a ε hs _).mpr (e ▸ entry_selected a ε hs i))

omit [LinearOrder J] [Fintype J] in
/-- The dual calculation for a different output subset. -/
theorem selected_column (M : Matrix I I ℂ) (h : Block a M)
    (s t : powersetCard I d) (hs : s.val = selected a ε) (ht : t ≠ s) :
    (M.submatrix (ofFinEmbEquiv.symm t) (ofFinEmbEquiv.symm s)).det = 0 := by
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix]
  exact selected_row a ε M.transpose (fun i k hik ↦ h k i hik.symm) s t hs ht

end BMSZ.Theory.FineExterior
