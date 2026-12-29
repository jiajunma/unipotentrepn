import CombUnipotent.Analytic.UnitGeometry
import CombUnipotent.Analytic.RegularActions
import CombUnipotent.Analytic.UnitConjugation
import CombUnipotent.Analytic.UnitLines
import CombUnipotent.Analytic.UnitLocal
import CombUnipotent.Analytic.UnitPeriods

/-! # Conjugation and continuous homomorphisms of complex algebras -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_conjugate_commute_iff {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (u : Rˣ) (x y : R) :
    Commute (unitAdj R u x) (unitAdj R u y) ↔ Commute x y := by
  have hinj : Function.Injective (unitAdj R u) := by
    intro a b hab
    have h := congrArg (unitAdj R u⁻¹) hab
    simpa [unitAdj, mul_assoc] using h
  constructor
  · intro h
    change unitAdj R u x * unitAdj R u y =
      unitAdj R u y * unitAdj R u x at h
    rw [← unit_conjugate_product u x y,
      ← unit_conjugate_product u y x] at h
    change x * y = y * x
    exact hinj h
  · intro h
    change x * y = y * x at h
    change unitAdj R u x * unitAdj R u y =
      unitAdj R u y * unitAdj R u x
    rw [← unit_conjugate_product u x y,
      ← unit_conjugate_product u y x, h]

theorem unit_conjugate_nilpotent {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (u : Rˣ) (x : R) :
    IsNilpotent (unitAdj R u x) ↔ IsNilpotent x := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply (unitAdj R u).injective
    rw [unit_conjugate_power, hn, map_zero]
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← unit_conjugate_power, hn, map_zero]

theorem unit_conjugate_spectrum {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (u : Rˣ) (x : R) :
    spectrum ℂ (unitAdj R u x) = spectrum ℂ x := by
  exact AlgEquiv.spectrum_eq (MulSemiringAction.toAlgEquiv ℂ R (ConjAct.toConjAct u)) x

theorem unit_morphism_adjoint {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (f : R →ₐ[ℂ] S) (u : Rˣ) (x : R) :
    f (unitAdj R u x) = unitAdj S (Units.map f.toMonoidHom u) (f x) := by
  change f ((u : R) * x * (↑(u⁻¹) : R)) =
    f (u : R) * f x * f (↑(u⁻¹) : R)
  rw [map_mul, map_mul]

theorem unit_morphism_reflects_period {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (f : R →ₐ[ℂ] S) (hf : Function.Injective f) (hc : Continuous f) (x y : R) :
    unitExp (f x) = unitExp (f y) ↔ unitExp x = unitExp y := by
  rw [← unit_exp_hom f hc x, ← unit_exp_hom f hc y]
  exact (Units.map_injective (f := f.toMonoidHom) hf).eq_iff

theorem unit_morphism_kernel_period {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (f : R →ₐ[ℂ] S)
    (hc : Continuous f) (x : R) :
    unitExp x ∈ (Units.map f.toMonoidHom).ker ↔ NormedSpace.exp (f x) = 1 := by
  rw [MonoidHom.mem_ker, unit_exp_hom f hc x]
  constructor
  · intro h
    have h' := congrArg (fun u : Sˣ => (u : S)) h
    exact h'
  · intro h
    apply Units.ext
    exact h

theorem unit_morphism_derivative_lines {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (f : R →ₐ[ℂ] S) (hc : Continuous f) (x : R) :
    HasDerivAt (fun t : ℂ => f (NormedSpace.exp (t • x))) (f x) 0 := by
  have hfun : (fun t : ℂ => f (NormedSpace.exp (t • x))) =
      (fun t : ℂ => (↑(unitExp (t • f x)) : S)) := by
    funext t
    have h := congrArg (fun u : Sˣ => (u : S)) (unit_exp_hom f hc (t • x))
    change f (NormedSpace.exp (t • x)) = NormedSpace.exp (f (t • x)) at h
    rw [map_smul] at h
    exact h
  rw [hfun]
  exact unit_exp_deriv_line (f x)

end BMSZ.Counting.Analytic
