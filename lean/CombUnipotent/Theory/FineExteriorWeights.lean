import CombUnipotent.Theory.FineExteriorFlips

/-! # The unique sign character in the full exterior algebra -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

open Set (powersetCard)
open Set.powersetCard

variable {I J : Type} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
    {d : ℕ} (a : I → J) (ε : J → Bool)

variable {H K : Type} [Group H] [Group K] (r : H →* K) (ρ : K →* Matrix I I ℂ)
    (χ : K →* ℂ)

/-- The two properties of the projected compact Levi needed for this
calculation. No splitting of a covering compact group is required. -/
structure Levi : Prop where
  blocks : ∀ h, Block a (ρ (r h))
  flips : ∀ i, ∃ h, ρ (r h) = flip i

/-- The compact inducing character, including the genuine twist. -/
def inducing (h : H) : ℂ := χ (r h) * blockSign a ε (ρ (r h))

variable {a r ρ} (L : Levi a r ρ)

private theorem nonzero (k : K) : χ k ≠ 0 := by
  intro e
  have h : χ k * χ k⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [e,zero_mul] at h
  exact zero_ne_one h

namespace Levi

include L

/-- Each wrong subset differs in membership of at least one coordinate.
The corresponding sign reversal forces the value there to vanish. -/
theorem vanishes (f : Weight r (inducing a ε r ρ χ) (fine ρ χ d))
    (s : powersetCard I d) (hs : s.val ≠ selected a ε) :
    f.val (Pi.single s 1) = 0 := by
  have hne : ∃ i, ¬ (i ∈ s.val ↔ i ∈ selected a ε) := by
    by_contra! h
    exact hs (Finset.ext h)
  obtain ⟨i,hi⟩ := hne
  obtain ⟨h,hh⟩ := L.flips i
  let g : Module.Dual ℂ (Coords I d) := f.val
  have eq := f.property h (Pi.single s 1)
  change g (twisted ρ χ d (r h) (Pi.single s 1)) =
    (χ (r h) * blockSign a ε (ρ (r h))) * g (Pi.single s 1) at eq
  rw [flip_vector ρ χ i _ hh,hh,flip_blockSign,map_smul,smul_eq_mul] at eq
  change g (Pi.single s 1) = 0
  by_contra hf
  have e := mul_left_cancel₀ (nonzero χ (r h)) (mul_right_cancel₀ hf eq)
  by_cases h₁ : i ∈ s.val <;> by_cases h₂ : i ∈ selected a ε <;>
    simp [h₁,h₂] at hi e <;> norm_num at e

/-- The selected coefficient is an intertwining functional for every
matrix in the compact Levi. -/
def coefficient (s : powersetCard I d) (hs : s.val = selected a ε) :
    Weight r (inducing a ε r ρ χ) (fine ρ χ d) :=
  ⟨LinearMap.proj s, by
    intro h v
    change twisted ρ χ d (r h) v s = inducing a ε r ρ χ h * v s
    rw [← coords_sum v]
    simp only [map_sum,map_smul,Finset.sum_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,minor]
    by_cases he : t = s
    · subst t
      rw [selected_minor a ε _ (L.blocks h) s hs,Pi.single_eq_same,mul_one]
      exact mul_comm _ _
    · rw [selected_row a ε _ (L.blocks h) s t hs he,Pi.single_eq_of_ne (Ne.symm he)]
      simp⟩

private theorem determined (f g : Weight r (inducing a ε r ρ χ) (fine ρ χ d))
    (he : ∀ s : powersetCard I d, s.val = selected a ε →
      f.val (Pi.single s 1) = g.val (Pi.single s 1)) : f = g := by
  apply Subtype.ext
  apply (Pi.basisFun ℂ (powersetCard I d)).ext
  intro t
  rw [Pi.basisFun_apply]
  by_cases ht : t.val = selected a ε
  · exact he t ht
  · exact (L.vanishes ε χ f t ht).trans (L.vanishes ε χ g t ht).symm

/-- In the correct degree, evaluation on the sign vector gives a
linear isomorphism with the scalars. -/
def evaluation (s : powersetCard I d) (hs : s.val = selected a ε) :
    Weight r (inducing a ε r ρ χ) (fine ρ χ d) ≃ₗ[ℂ] ℂ where
  toFun f := f.val (Pi.single s 1)
  invFun z := z • L.coefficient ε χ s hs
  left_inv f := by
    apply L.determined ε χ
    intro t ht
    have e : t = s := Subtype.ext (ht.trans hs.symm)
    subst t
    change f.val (Pi.single s 1) * (Pi.single s 1 : Coords I d) s = _
    rw [Pi.single_eq_same,mul_one]
  right_inv z := by
    change z * (Pi.single s 1 : Coords I d) s = z
    rw [Pi.single_eq_same,mul_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Compact Levi multiplicity, in all degrees including zero. -/
theorem weight_rank :
    Module.finrank ℂ (Weight r (inducing a ε r ρ χ) (fine ρ χ d)) =
      if d = (selected a ε).card then 1 else 0 := by
  split
  next h =>
    let s : powersetCard I d := ⟨selected a ε,h.symm⟩
    rw [(L.evaluation ε χ s rfl).finrank_eq,Module.finrank_self]
  next h =>
    have : Subsingleton (Weight r (inducing a ε r ρ χ) (fine ρ χ d)) := by
      refine ⟨fun f g ↦ L.determined ε χ f g ?_⟩
      intro s hs
      exact (h (by rw [← hs]; exact s.property.symm)).elim
    exact Module.finrank_eq_zero_of_subsingleton _ _

end Levi

end BMSZ.Theory.FineExterior
