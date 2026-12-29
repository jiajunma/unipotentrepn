import CombUnipotent.CountingProof.DualModels

/-! # The prescribed monomial Gram matrix

Each row has one nonzero entry. Applying the partner
involution exchanges the two vectors of each hyperbolic pair.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup

open Module
open scoped Classical

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]

/-- The bilinear form whose row at `i` has coefficient `c i` in column `p i`. -/
def gramForm (b : Basis ι ℂ V) (p : ι → ι) (c : ι → ℂ) : LinearMap.BilinForm ℂ V :=
  b.constr ℂ (fun i ↦ c i • b.coord (p i))

theorem gramForm_apply (b : Basis ι ℂ V) (p : ι → ι) (c : ι → ℂ) (i j : ι) :
    gramForm b p c (b i) (b j) = if p i = j then c i else 0 := by
  rw [gramForm, b.constr_basis, LinearMap.smul_apply, smul_eq_mul,
    b.coord_apply, b.repr_self_apply]
  by_cases h : p i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem gramForm_swap (b : Basis ι ℂ V) {p : ι → ι} {c : ι → ℂ} {ε : ℂ}
    (hp : Function.Involutive p) (hc : ∀ i, c (p i) = ε * c i) (x y : V) :
    gramForm b p c y x = ε * gramForm b p c x y := by
  -- Compare the flipped and scaled forms on pairs of basis vectors.
  have he : (gramForm b p c).flip = ε • gramForm b p c := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change gramForm b p c (b j) (b i) = ε * gramForm b p c (b i) (b j)
    rw [gramForm_apply, gramForm_apply]
    by_cases h : p i = j
    · subst j
      simp [hp i, hc i]
    · have h' : p j ≠ i := by
        intro hij
        exact h (by rw [← hij, hp j])
      simp [h, h']
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

theorem gramForm_regular (b : Basis ι ℂ V) {p : ι → ι} {c : ι → ℂ} {ε : ℂ}
    (hp : Function.Involutive p) (hc : ∀ i, c (p i) = ε * c i)
    (hz : ∀ i, c i ≠ 0) : (gramForm b p c).Nondegenerate := by
  -- Testing against `b (p i)` recovers the `i`th coordinate up to a nonzero scalar.
  have hr : ∀ y : V, (∀ x : V, gramForm b p c x y = 0) → y = 0 := by
    intro y hy
    apply b.forall_coord_eq_zero_iff.mp
    intro i
    have hi := hy (b (p i))
    rw [gramForm, b.constr_basis, LinearMap.smul_apply, smul_eq_mul, hp i] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hz (p i))
  refine ⟨?_, hr⟩
  intro x hx
  apply hr x
  intro y
  rw [gramForm_swap b hp hc x y, hx y, mul_zero]

end BMSZ.Counting.DualGroup
