import Mathlib.RepresentationTheory.Induced
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Basic.Complex.Basic

/-!
# Induction on the generators of the coinvariant model

Mathlib writes a generator as [g,v] and lets x act by replacing g
by g x⁻¹. This convention accounts for the inverse in the extension
of an intertwiner. We use these maps for Counting, Lemma 8.4.
-/

noncomputable section
namespace BMSZ.Counting.Induction
open Representation
open scoped TensorProduct MonoidAlgebra

variable {H G : Type*} [Group H] [Group G] {V W : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (i : H →* G) (σ : Representation ℂ H V)

theorem relation (h : H) (g : G) (v : V) :
    IndV.mk i σ (i h * g) (σ h v) = IndV.mk i σ g v := by
  have e := Coinvariants.mk_self_apply (Representation.tprod ((leftRegular ℂ G).comp i) σ) h
    (MonoidAlgebra.single g (1:ℂ) ⊗ₜ[ℂ] v)
  simpa [IndV.mk,ofMulAction_single] using e

/-- A linear map out of an induced module is specified by a balanced family. -/
def descend (f : G → V →ₗ[ℂ] W)
    (h : ∀ a g v, f (i a * g) (σ a v) = f g v) : IndV i σ →ₗ[ℂ] W :=
  Coinvariants.lift _
    (TensorProduct.lift <| (Finsupp.lift _ _ _ f) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap) fun a ↦ by
    ext g v
    simp only [LinearMap.coe_comp,Function.comp_apply,MonoidAlgebra.lsingle_apply]
    simp [ofMulAction_single,h]

@[simp]
theorem descend_mk (f : G → V →ₗ[ℂ] W) (h : ∀ a g v, f (i a * g) (σ a v) = f g v)
    (g : G) (v : V) : descend i σ f h (IndV.mk i σ g v) = f g v := by
  simp [descend,IndV.mk]

theorem ext {A B : IndV i σ →ₗ[ℂ] W}
    (h : ∀ g v, A (IndV.mk i σ g v) = B (IndV.mk i σ g v)) : A = B :=
  IndV.hom_ext i σ fun g ↦ LinearMap.ext (h g)

variable (ρ : Representation ℂ G W) (j : V →ₗ[ℂ] W)

/-- Frobenius extension, with explicit value on every generator. -/
def extend (hj : ∀ h v, j (σ h v) = ρ (i h) (j v)) :
    (ind i σ).IntertwiningMap ρ where
  toLinearMap := descend i σ (fun g ↦ ρ g⁻¹ ∘ₗ j) (by
    intro a g v
    simp only [LinearMap.comp_apply,hj,mul_inv_rev]
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right])
  isIntertwining' x := by
    ext
    simp [descend]

theorem extend_mk (hj : ∀ h v, j (σ h v) = ρ (i h) (j v)) (g : G) (v : V) :
    extend i σ ρ j hj (IndV.mk i σ g v) = ρ g⁻¹ (j v) := by
  simp [extend,descend,IndV.mk]

/-- Certify an induced equivalence by its generator formulas. -/
def certify (hj : ∀ h v, j (σ h v) = ρ (i h) (j v)) (r : W →ₗ[ℂ] IndV i σ)
    (hl : ∀ g v, r (ρ g⁻¹ (j v)) = IndV.mk i σ g v)
    (hr : ∀ w, extend i σ ρ j hj (r w) = w) : (ind i σ).Equiv ρ := by
  let f := extend i σ ρ j hj
  have he : r ∘ₗ f.toLinearMap = LinearMap.id := by
    apply ext i σ
    intro g v
    change r (extend i σ ρ j hj (IndV.mk i σ g v)) = IndV.mk i σ g v
    rw [extend_mk,hl]
  let e : IndV i σ ≃ₗ[ℂ] W :=
    { f.toLinearMap with
      invFun := r
      left_inv := fun x ↦ LinearMap.congr_fun he x
      right_inv := hr }
  exact Representation.Equiv.mk e f.isIntertwining'

/-- The single-coset case, including the Weyl group at rank zero. -/
def full (hi : Function.Surjective i) :
    (ind i (ρ.comp i)).Equiv ρ := by
  refine certify i (ρ.comp i) ρ LinearMap.id (fun _ _ ↦ rfl)
    (IndV.mk i _ 1) ?_ ?_
  · intro g w
    obtain ⟨a,ha⟩ := hi g⁻¹
    have e := relation i (ρ.comp i) a g w
    simpa [ha] using e
  · intro w
    rw [extend_mk]
    simp

/-- When the two coset images give direct-sum coordinates in the proposed
target, the Frobenius extension of the first inclusion is an isomorphism. -/
def two (t : G) (cover : ∀ g, ∃ a, i a * g = 1 ∨ i a * g = t⁻¹)
    (hj : ∀ h v, j (σ h v) = ρ (i h) (j v))
    (hc : Function.Bijective (j.coprod (ρ t ∘ₗ j))) : (ind i σ).Equiv ρ := by
  let c := LinearEquiv.ofBijective _ hc
  let b := (IndV.mk i σ 1).coprod (IndV.mk i σ t⁻¹)
  let r := b ∘ₗ c.symm.toLinearMap
  have rb (x y : V) : r (j x + ρ t (j y)) = IndV.mk i σ 1 x + IndV.mk i σ t⁻¹ y := by
    change b (c.symm (c (x,y))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  let f := extend i σ ρ j hj
  refine certify i σ ρ j hj r ?_ ?_
  · intro g v
    rw [← extend_mk i σ ρ j hj]
    obtain ⟨a,ha⟩ := cover g
    rw [← relation i σ a g v]
    rcases ha with ha | ha
    · rw [ha,extend_mk]
      simpa using rb (σ a v) 0
    · rw [ha,extend_mk,inv_inv]
      simpa using rb 0 (σ a v)
  · intro w
    obtain ⟨⟨x,y⟩,rfl⟩ := c.surjective w
    change f (r (j x + ρ t (j y))) = j x + ρ t (j y)
    rw [rb,map_add]
    unfold f
    rw [extend_mk,extend_mk]
    simp

@[simp]
theorem two_mk (t : G) (cover : ∀ g, ∃ a, i a * g = 1 ∨ i a * g = t⁻¹)
    (hj : ∀ h v, j (σ h v) = ρ (i h) (j v))
    (hc : Function.Bijective (j.coprod (ρ t ∘ₗ j))) (g : G) (v : V) :
    two i σ ρ j t cover hj hc (IndV.mk i σ g v) = ρ g⁻¹ (j v) :=
  extend_mk i σ ρ j hj g v

@[simp]
theorem full_mk (hi : Function.Surjective i) (g : G) (w : W) :
    full i ρ hi (IndV.mk i (ρ.comp i) g w) = ρ g⁻¹ w :=
  extend_mk i (ρ.comp i) ρ LinearMap.id (fun _ _ ↦ rfl) g w

end BMSZ.Counting.Induction
