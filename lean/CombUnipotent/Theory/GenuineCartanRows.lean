import CombUnipotent.Theory.GenuineCartanPresentation

/-! # Reading a normalizer from the symplectic coordinates -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

open ClassicalSpace (Coord symplectic)
open scoped ComplexConjugate
variable {n : ℕ}

variable {f : Plane n ≃ₗ[ℂ] Plane n} {q : Torus n → Torus n}

def CarriesAxis (f : Plane n ≃ₗ[ℂ] Plane n) (q : Torus n → Torus n) : Prop :=
  ∀ a x, f (scale a x) = scale (q a) (f x)

/-- Each row of the first half of an invertible symplectic matrix
has a nonzero coefficient. -/
theorem pick (f : Plane n ≃ₗ[ℂ] Plane n) (i : Fin n) :
    ∃ j : Fin n, (f (Pi.single j 1,0)).1 i ≠ 0 ∨ (f (0,Pi.single j 1)).1 i ≠ 0 := by
  by_contra! h
  let L : Plane n →ₗ[ℂ] ℂ :=
    LinearMap.proj i ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ f.toLinearMap
  have hl : L.comp (LinearMap.inl ℂ _ _) = 0 := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact (h j).1
  have hr : L.comp (LinearMap.inr ℂ _ _) = 0 := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact (h j).2
  obtain ⟨⟨x,y⟩,hv⟩ := f.surjective (1,0)
  have hz : L (x,y) = 0 := by
    have hx : L (x,0) = 0 := LinearMap.congr_fun hl x
    have hy : L (0,y) = 0 := LinearMap.congr_fun hr y
    rw [show (x,y) = (x,0) + ((0 : Coord n),y) by simp,map_add,hx,hy,zero_add]
  change (f (x,y)).1 i = 0 at hz
  rw [hv] at hz
  exact one_ne_zero hz

theorem read (h : CarriesAxis f q) (i : Fin n) :
    ∃ j : Fin n, (∀ a, q a i = a j) ∨ (∀ a, q a i = (a j)⁻¹) := by
  obtain ⟨j,hj|hj⟩ := pick f i
  · refine ⟨j,Or.inl (fun a ↦ ?_)⟩
    have he : scale a (Pi.single j 1,0) =
        ((a j).val : ℂ) • (Pi.single j 1,(0 : Coord n)) := by
      ext k <;> by_cases hk : k = j <;> simp [scale,hk]
    have hu := h a (Pi.single j 1,0)
    rw [he,map_smul] at hu
    apply Units.ext
    apply Complex.ofReal_injective
    exact mul_right_cancel₀ hj (congrArg (fun v ↦ v.1 i) hu.symm)
  refine ⟨j,Or.inr (fun a ↦ ?_)⟩
  have he : scale a (0,Pi.single j 1) =
      (((a j).val⁻¹ : ℝ) : ℂ) • ((0 : Coord n),Pi.single j 1) := by
    ext k <;> by_cases hk : k = j <;> simp [scale,hk]
  have hu := h a (0,Pi.single j 1)
  rw [he,map_smul] at hu
  apply Units.ext
  apply Complex.ofReal_injective
  rw [Units.val_inv_eq_inv_val]
  exact mul_right_cancel₀ hj (congrArg (fun v ↦ v.1 i) hu.symm)

/-- Invertibility forces every input coordinate to appear. Testing
with a single minus sign also handles the inverted coordinates. -/
theorem signed (h : CarriesAxis f q) : ∃ g : SignedPerm (Fin n), ∀ a, q a = pull g a := by
  have hi : Function.Injective q := by
    intro a b e
    apply injective_axis
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    apply f.injective
    exact (h a v).trans (by rw [e]; exact (h b v).symm)
  choose p hp using read h
  have hs : Function.Surjective p := by
    intro k
    by_contra hk
    have ha : q (Pi.mulSingle k (-1)) = q 1 := by
      funext i
      have hne : p i ≠ k := fun h ↦ hk ⟨i,h⟩
      rcases hp i with ht|ht <;> rw [ht,ht,Pi.mulSingle_eq_of_ne hne,Pi.one_apply]
    have he := congrFun (hi ha) k
    have ht : (-1 : ℝ) = 1 := by simpa using congrArg Units.val he
    norm_num at ht
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective p
    ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
  let ε : Fin n → ℂ := fun i ↦ if ∀ a, q a i = a (p i) then 1 else -1
  have he (i : Fin n) : ε i * ε i = 1 := by unfold ε; split <;> simp
  refine ⟨⟨e,ε,he⟩,fun a ↦ ?_⟩
  funext i
  change q a i = if ε i = 1 then a (p i) else (a (p i))⁻¹
  by_cases ht : ∀ b, q b i = b (p i)
  · simp [ε,ht]
  have hu := (hp i).resolve_left ht
  norm_num [ε,ht,hu a]

end BMSZ.Theory.GenuineCartan
