import CombUnipotent.AC.Annihilator
import Mathlib.RingTheory.Smooth.Basic

/-! # The two general geometric lemmas of JAMS §8

The first statement uses the actual fibre quotient of an equivariant module.
The second is local on both varieties. We give the affine statement and make
the middle exactness, including in the empty case, explicit.
-/

noncomputable section

namespace BMSZ.AC
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
  {Q : ClassicalSpace V}

/-- JAMS 8.14. Equivariant evaluation at a point is bijective. Representatives
of stabilizer-invariant classes are used so that no choice of section appears. -/
def HomogeneousEvaluation (s : Cover G Q) : Prop :=
  ClassicalCover s →
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsReduced A]
    (r : G →* (A ≃ₐ[ℂ] A)), Rational s (fun g ↦ (r g).toLinearEquiv.toLinearMap) →
    ∀ z : A →ₐ[ℂ] ℂ, (∀ y : A →ₐ[ℂ] ℂ, ∃ g, ∀ a, y a = z (r g a)) →
    ∀ (X : Type) [AddCommGroup X] [Module ℂ X] [Module A X] [IsScalarTower ℂ A X]
      [Module.Finite A X] (k : G →* Module.End ℂ X), Rational s k →
      (∀ g a x, k g (a • x) = (r g a) • k g x) →
      ∀ v : X, (∀ g : G, (∀ a, z (r g a) = z a) →
        k g v - v ∈ multiple X (RingHom.ker z.toRingHom)) →
        ∃! w : X, (∀ g : G, k g w = w) ∧ w - v ∈ multiple X (RingHom.ker z.toRingHom)

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  (f : B →ₐ[ℂ] A) (p : B →ₐ[ℂ] ℂ)

def fibreIdeal : Ideal A := Ideal.map f.toRingHom (RingHom.ker p.toRingHom)

/-- The kernel of the tangent map equals the tangent space of the reduced
fibre. There is no assertion of surjectivity onto the tangent space at p. -/
def MiddleExact : Prop :=
  ∀ x : A →ₐ[ℂ] ℂ, x.comp f = p →
    ∀ d : A →ₗ[ℂ] ℂ, (∀ a b, d (a*b) = x a * d b + x b * d a) →
      ((∀ b, d (f b) = 0) ↔ ∀ a ∈ (fibreIdeal f p).radical, d a = 0)

/-- JAMS 8.18 on affine charts. Smoothness is assumed on the reduction
of the fibre, never on its scheme structure. -/
def TangentCriterion : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [Algebra.Smooth ℂ A] [Algebra.Smooth ℂ B] (f : B →ₐ[ℂ] A) (p : B →ₐ[ℂ] ℂ),
    Algebra.Smooth ℂ (A ⧸ (fibreIdeal f p).radical) →
    ((fibreIdeal f p).IsRadical ↔ MiddleExact f p)

theorem in_fibre (b : B) : f b - algebraMap ℂ A (p b) ∈ fibreIdeal f p := by
  rw [← f.commutes,← map_sub]
  exact Ideal.mem_map_of_mem f.toRingHom
    (show b - algebraMap ℂ B (p b) ∈ RingHom.ker p.toRingHom from
      RingHom.mem_ker.mpr (by simp))

theorem tangent_zero (x : A →ₐ[ℂ] ℂ) (d : A →ₗ[ℂ] ℂ)
    (hd : ∀ a b, d (a*b) = x a * d b + x b * d a) (z : ℂ) :
    d (algebraMap ℂ A z) = 0 := by
  have h := hd 1 1
  simp only [one_mul,map_one] at h
  have h1 : d 1 = 0 := by
    exact (add_left_cancel (show d 1 + d 1 = d 1 + 0 by rw [add_zero]; exact h.symm))
  rw [Algebra.algebraMap_eq_smul_one,map_smul,h1,smul_zero]

theorem reduced_exact (h : (fibreIdeal f p).IsRadical) : MiddleExact f p := by
  intro x hx d hd
  constructor
  · intro hz
    let J : Ideal A :=
      { carrier := {a | x a = 0 ∧ d a = 0}
        zero_mem' := ⟨map_zero _,map_zero _⟩
        add_mem' := fun {a b} ha hb ↦ by
          change x (a+b) = 0 ∧ d (a+b) = 0
          rw [map_add,map_add,ha.1,hb.1,ha.2,hb.2,zero_add]
          exact ⟨rfl,rfl⟩
        smul_mem' := fun a b hb ↦ by
          change x (a*b) = 0 ∧ d (a*b) = 0
          rw [map_mul,hd,hb.1,hb.2,mul_zero,zero_mul,zero_add]
          exact ⟨rfl,rfl⟩ }
    have hJ : fibreIdeal f p ≤ J := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro b hb
      exact ⟨by change x.comp f b = 0; rw [hx]; exact RingHom.mem_ker.mp hb,hz b⟩
    exact fun _ ha ↦ (hJ (h ha)).2
  intro hz b
  have he := hz _ (Ideal.le_radical (in_fibre f p b))
  rwa [map_sub,tangent_zero x d hd,sub_zero] at he

end BMSZ.AC
