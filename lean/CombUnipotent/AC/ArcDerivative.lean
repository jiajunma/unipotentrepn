import CombUnipotent.AC.ArcCoordinates

/-! # Differentiation of conjugation on the enveloping algebra at the identity -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical Topology ComplexConjugate
open Filter Graded
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable [FiniteDimensional ℂ V]

variable {r : ℂ → Q.isometryGroup} {x : matrixLie Q}
    (hr : r 0 = 1) (hp : Variation (fun z ↦ (r z).val.toLinearMap) x.val)
    (hq : Variation (fun z ↦ ((r z)⁻¹).val.toLinearMap) (-x.val))

include hr hp hq

theorem adjoint_derivative (y : matrixLie Q) (l : Module.Dual ℂ (matrixLie Q)) :
    HasDerivAt (fun z ↦ l (adjoint (r z) y)) (l ⁅x,y⁆) 0 := by
  obtain ⟨f,hf⟩ := matrix_test l
  have h := (hp.product (Variation.const y.val)).product hq
  simp only [hr,inv_one,show (1 : Q.isometryGroup).val.toLinearMap = 1 from rfl,
    mul_zero,add_zero,mul_one,one_mul,mul_neg,← sub_eq_add_neg] at h
  simp_rw [← hf]
  exact variation_test h f

/-- The inner derivation on the enveloping algebra. -/
def comm (x : matrixLie Q) (u : algebra Q) := ι ℂ x * u - u * ι ℂ x

theorem twist_derivative (u : algebra Q) (φ : Module.Dual ℂ (algebra Q)) :
    HasDerivAt (fun z ↦ φ (twist (r z) u)) (φ (comm x u)) 0 := by
  let i := ι ℂ (L := matrixLie Q)
  have hu : u ∈ Algebra.adjoin ℂ (Set.range i) := by
    rw [show Algebra.adjoin ℂ (Set.range i) = ⊤ from AV.enveloping_generated (matrixLie Q)]
    trivial
  induction hu using Algebra.adjoin_induction generalizing φ with
  | mem u hu =>
    obtain ⟨y,rfl⟩ := hu
    have he : comm x (ι ℂ y) = ι ℂ ⁅x,y⁆ :=
      ((LieHom.map_lie (ι ℂ) x y).trans (LieRing.of_associative_ring_bracket _ _)).symm
    simp only [i,twist_gen,he]
    exact adjoint_derivative hr hp hq y (φ.comp i.toLinearMap)
  | algebraMap c =>
    simp only [AlgEquiv.commutes,comm,Algebra.commutes c _,sub_self,map_zero]
    exact hasDerivAt_const _ _
  | add u v _ _ h k =>
    have he : comm x (u+v) = comm x u + comm x v := by
      rw [comm,mul_add,add_mul,add_sub_add_comm]
      rfl
    simp only [map_add,he]
    exact (h φ).add (k φ)
  | mul u v _ _ h k =>
    obtain ⟨n,f,g,he,hd⟩ := product_tests u (comm x u) φ
    have hu : ∀ w, φ (u*w) = ∑ j, f j u * g j w := by
      simpa only [twist_one] using he 1
    have ht : comm x (u*v) = comm x u * v + u * comm x v := by
      simp only [comm,sub_mul,mul_sub,mul_assoc]
      abel
    have hl := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (h (f j)).fun_mul (k (g j))
    simp only [hr,twist_one] at hl
    simp only [map_mul,he,ht,map_add,hu,hd,← Finset.sum_add_distrib]
    exact hl

end BMSZ.AC.Isometry
