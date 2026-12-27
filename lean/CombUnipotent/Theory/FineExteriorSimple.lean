import CombUnipotent.Theory.FineExteriorSimpleLine

/-! # Irreducibility of the exterior compact types -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

open Set (powersetCard)
open Set.powersetCard
variable {I K : Type} [LinearOrder I] [Fintype I] [Group K]
    {ρ : K →* Matrix I I ℂ} {χ : K →* ℂ} {d : ℕ}

/-- The two matrix lifts used to prove irreducibility. -/
structure Signed (ρ : K →* Matrix I I ℂ) : Prop where
  reflection : ∀ i, ∃ k, ρ k = flip i
  permute : ∀ σ : Equiv.Perm I, ∃ k, ∀ i j, i ≠ σ j → ρ k i j = 0

/-- A projection whose image contains the real orthogonal matrices. -/
def ContainsO (ρ : K →* Matrix I I ℂ) : Prop :=
  ∀ M : Matrix I I ℝ, M ∈ Matrix.orthogonalGroup I ℝ → ∃ k, ρ k = M.map Complex.ofReal

theorem ContainsO.conjugate (hρ : ContainsO ρ) : ContainsO (FineExterior.conjugate ρ) := by
  intro M hM
  obtain ⟨k,hk⟩ := hρ M hM
  refine ⟨k,?_⟩
  ext i j
  change (starRingEnd ℂ) (ρ k i j) = _
  rw [hk,Matrix.map_apply,Complex.conj_ofReal]

/-- Both lift conditions follow from the usual compact projection. -/
theorem ContainsO.signed (hρ : ContainsO ρ) : Signed ρ := by
  constructor
  · intro i
    let f : I → ℝ := fun j ↦ if j = i then -1 else 1
    have hm : Matrix.diagonal f ∈ Matrix.orthogonalGroup I ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff,Matrix.diagonal_transpose,
        Matrix.diagonal_mul_diagonal]
      have h : (fun j ↦ f j * f j) = fun _ ↦ 1 := by
        funext j
        by_cases he : j = i <;> simp [f,he]
      rw [h,Matrix.diagonal_one]
    obtain ⟨k,hk⟩ := hρ _ hm
    refine ⟨k,?_⟩
    ext j l
    rw [hk,Matrix.map_apply,flip,Matrix.diagonal_apply,Matrix.diagonal_apply]
    unfold f
    split_ifs <;> simp
  · intro σ
    let M : Matrix I I ℝ := .of fun i j ↦ if σ.symm i = j then 1 else 0
    have hm : M ∈ Matrix.orthogonalGroup I ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      simp [Matrix.mul_apply,M,Matrix.one_apply,eq_comm]
    obtain ⟨k,hk⟩ := hρ _ hm
    refine ⟨k,?_⟩
    intro i j hij
    have h : σ.symm i ≠ j := fun e ↦ hij (by rw [← e,σ.apply_symm_apply])
    simp [hk,M,h]

/-- With all sign changes and a transitive action on subsets, every
nonzero invariant submodule is the whole exterior power. -/
theorem Signed.simple (h : Signed ρ) (χ : K →* ℂ) (hd : d ≤ Fintype.card I) :
    (fine ρ χ d).Simple := by
  have : Nonempty (powersetCard I d) := by
    rw [Set.powersetCard.nonempty_iff]
    simpa using hd
  constructor
  · exact inferInstanceAs (Nontrivial (Coords I d))
  · intro W _ hw
    change Submodule ℂ (Coords I d) at W
    change ∀ k v, v ∈ W → twisted ρ χ d k v ∈ W at hw
    by_cases hW : W = ⊥
    · exact Or.inl hW
    right
    obtain ⟨v,hv,hvn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    obtain ⟨s,hs⟩ : ∃ s, v s ≠ 0 := by
      by_contra! hz
      exact hvn (funext hz)
    have hw' := coordinate_mem h.reflection W hw s hv hs
    have hall (t : powersetCard I d) : Pi.single t 1 ∈ W := by
      obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq s.val t.val
        (s.property.trans t.property.symm)
      obtain ⟨k,hk⟩ := h.permute σ
      exact coordinate_mem h.reflection W hw t (hw k _ hw') (permuting σ k hk s t hσ)
    apply Submodule.eq_top_iff'.mpr
    intro x
    rw [← coords_sum x]
    exact W.sum_mem fun t _ ↦ W.smul_mem _ (hall t)

theorem ContainsO.types_simple (h : ContainsO ρ) (χ : K →* ℂ)
    (l : Fin (Fintype.card I + 1)) : (types ρ χ l).Simple :=
  h.signed.simple χ (Nat.sub_le _ _)

/-- Different exterior degrees have distinct joint sign weights, even
when their dimensions agree. -/
theorem Signed.distinct (h : Signed ρ) (χ : K →* ℂ)
    (l m : Fin (Fintype.card I + 1))
    (f : (types ρ χ l).V →L[ℂ] (types ρ χ m).V)
    (hf : (types ρ χ l).Intertwines (types ρ χ m) f)
    (hi : Function.Injective f) : l = m := by
  let d := Fintype.card I - l.val
  let u := Fintype.card I - m.val
  obtain ⟨s⟩ : Nonempty (powersetCard I d) := by
    rw [Set.powersetCard.nonempty_iff]
    simp [d]
  let g : Coords I d →L[ℂ] Coords I u := f
  let v : Coords I d := Pi.single s 1
  obtain ⟨t,ht⟩ : ∃ t, g v t ≠ 0 := by
    by_contra! hzero
    have he : g v = 0 := funext hzero
    have hv : v = 0 := hi (he.trans (map_zero g).symm)
    have := congrFun hv s
    simp [v] at this
  have hst : s.val = t.val := by
    ext i
    obtain ⟨k,hk⟩ := h.reflection i
    have he : g (twisted ρ χ d k (Pi.single s 1)) t =
        twisted ρ χ u k (g v) t := congrFun (hf k v) t
    rw [flip_vector ρ χ i _ hk,map_smul,Pi.smul_apply,smul_eq_mul,flip_coordinate i _ hk] at he
    have hn : χ k ≠ 0 := (χ.toHomUnits k).ne_zero
    have eq := mul_left_cancel₀ hn (mul_right_cancel₀ ht he)
    by_cases h₁ : i ∈ s.val <;> by_cases h₂ : i ∈ t.val <;> simp [h₁,h₂] at eq ⊢ <;> norm_num at eq
  have he : d = u := s.property.symm.trans ((congrArg Finset.card hst).trans t.property)
  omega

end BMSZ.Theory.FineExterior
