import CombUnipotent.CountingProof.BlockSigns

/-! # The orbit determines the GL character, including repeated blocks -/

noncomputable section
namespace BMSZ.Counting.BlockSigns
open Orbit TypeA

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  {n : J → ℕ} {m : K → ℕ} {σ : J → Bool} {τ : K → Bool}
  {e : Coords n ≃ I} {f : Coords m ≃ I}

/-- Equal block multiplicities suffice to match the factors by a permutation. -/
theorem match_blocks (h : ∀ b l, (blocks n σ b l).card = (blocks m τ b l).card) :
    ∃ p : J ≃ K, (∀ j, m (p j) = n j) ∧ (∀ j, τ (p j) = σ j) := by
  let u (j : J) := (σ j,n j)
  let v (j : K) := (τ j,m j)
  have hf (r : Bool × ℕ) :
      Fintype.card {j // u j = r} = Fintype.card {j // v j = r} := by
    obtain ⟨b,l⟩ := r
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have hu : (Finset.univ.filter fun j ↦ u j = (b,l)) = blocks n σ b l := by
      ext j
      simp [u,blocks]
    have hv : (Finset.univ.filter fun j ↦ v j = (b,l)) = blocks m τ b l := by
      ext j
      simp [v,blocks]
    rw [hu,hv,h b l]
  let E (r : Bool × ℕ) : {j // u j = r} ≃ {j // v j = r} :=
    Fintype.equivOfCardEq (hf r)
  let p := (Equiv.sigmaFiberEquiv u).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv v))
  have hp (j : J) : v (p j) = u j := (E (u j) ⟨j,rfl⟩).property
  exact ⟨p,fun j ↦ congrArg Prod.snd (hp j),fun j ↦ congrArg Prod.fst (hp j)⟩

/-- With positive block sizes, the orbit is equivalent to a multiset of
signed lengths. The result holds for the even group and the full group. -/
theorem orbit_iff_blocks {W : Subgroup (SignedPerm I)}
    (hw : ∀ p, SignedPerm.permute p ∈ W) (hn : ∀ j, 0 < n j) (hm : ∀ j, 0 < m j) :
    orbit W (parameter σ e) = orbit W (parameter τ f) ↔
      ∀ b l, (blocks n σ b l).card = (blocks m τ b l).card := by
  constructor
  · intro h b l
    cases l with
    | zero =>
      have h₁ (j : J) := (hn j).ne'
      have h₂ (j : K) := (hm j).ne'
      simp [blocks,h₁,h₂]
    | succ l => exact recover h b (Nat.succ_pos l)
  · intro h
    obtain ⟨p,hp,hq⟩ := match_blocks h
    exact reorder hw p hp hq

variable {xs : DualPart} {hs : xs.SortedGE}

/-- The index set has exactly the required Cartan rank. -/
theorem card_coords (xs : DualPart) : Fintype.card (Coords xs.get) = xs.sum := by
  simp only [Coords, Fintype.card_sigma, Fintype.card_fin, ← List.sum_ofFn, List.ofFn_get]

def number (xs : DualPart) : Coords xs.get ≃ Fin xs.sum :=
  Fintype.equivFinOfCardEq (card_coords xs)

def chars (a : AR (diagram xs hs)) (j : Fin xs.length) := a.sign j.val

theorem column_get (hs : xs.SortedGE) (j : Fin xs.length) :
    (diagram xs hs).colLen j.val = xs.get j := by
  simp [column_diagram, List.getD_eq_getElem?_getD,j.isLt]

theorem chars_iff (a : AR (diagram xs hs)) (j : Fin xs.length) :
    chars a j = true ↔ a.erase.val.colLen j.val < xs.get j := by
  rw [chars, AR.sign_iff, column_get]

/-- Among the columns of any given height the sign characters occur last. -/
theorem chars_suffix (a : AR (diagram xs hs)) {i j : Fin xs.length}
    (hij : i ≤ j) (he : xs.get i = xs.get j) (hi : chars a i = true) :
    chars a j = true := by
  rw [chars_iff,← he]
  exact lt_of_le_of_lt (a.erase.val.colLen_anti _ _ hij) ((chars_iff a i).mp hi)

def suffix (xs : DualPart) (j : Fin xs.length) :=
  Finset.univ.filter fun i : Fin xs.length ↦ j ≤ i ∧ xs.get i = xs.get j

theorem chars_recover (a : AR (diagram xs hs)) (j : Fin xs.length) :
    chars a j = true ↔
    (suffix xs j).card ≤ (blocks xs.get (chars a) true (xs.get j)).card := by
  constructor
  · intro h
    apply Finset.card_le_card
    intro i hi
    obtain ⟨_,hij,he⟩ := Finset.mem_filter.mp hi
    exact mem_blocks.mpr ⟨chars_suffix a hij he.symm h,he⟩
  · intro h
    by_contra hn
    apply (not_lt_of_ge h)
    apply Finset.card_lt_card
    constructor
    · intro i hi
      obtain ⟨hb,he⟩ := mem_blocks.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,he⟩
      exact le_of_not_gt fun hlt ↦ hn (chars_suffix a hlt.le he hb)
    · intro hsub
      exact hn (mem_blocks.mp (hsub (by simp [suffix]))).1

/-- Direct threshold test for the sign of an individual block. -/
theorem chars_mass (a : AR (diagram xs hs)) (l : Coords xs.get ≃ I)
    (j : Fin xs.length) {k : ℕ} (hk : xs.get j = k+1) :
    chars a j = true ↔
      mass (parameter (chars a) l) true (k+2) + 2 * (suffix xs j).card ≤
        mass (parameter (chars a) l) true k := by
  rw [chars_recover, hk, mass_step l (chars a) true k]
  omega

theorem chars_injective : Function.Injective (chars (hs := hs)) := by
  intro a b he
  apply AR.sign_inj
  funext j
  by_cases hj : j < xs.length
  · exact congrFun he ⟨j,hj⟩
  apply Bool.eq_iff_iff.mpr
  simp [AR.sign_iff, column_diagram,List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (le_of_not_gt hj)]

/-- Equality of orbits implies equality of paintings for any numberings,
even if the numbering depends on the painting. -/
theorem recover_painting {W : Subgroup (SignedPerm I)}
    {a b : AR (diagram xs hs)} {l r : Coords xs.get ≃ I}
    (h : orbit W (parameter (chars a) l) = orbit W (parameter (chars b) r)) : a = b := by
  apply chars_injective
  funext j
  apply Bool.eq_iff_iff.mpr
  by_cases hj : 0 < xs.get j
  · rw [chars_recover,chars_recover,recover h true hj]
  · rw [chars_iff, chars_iff, Nat.eq_zero_of_not_pos hj]
    simp

theorem orbit_iff_painting {W : Subgroup (SignedPerm I)}
    (hw : ∀ p, SignedPerm.permute p ∈ W)
    {a b : AR (diagram xs hs)} {l r : Coords xs.get ≃ I} :
    orbit W (parameter (chars a) l) = orbit W (parameter (chars b) r) ↔ a = b := by
  refine ⟨recover_painting,?_⟩
  rintro rfl
  exact reorder hw (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)

end BMSZ.Counting.BlockSigns
