import CombUnipotent.AC.NilpotentInputs
import CombUnipotent.Analysis.IntegralCycleFamilyNilCharacteristic
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # The reduced ideal of the nilpotent part of the Cartan slice -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

open Cycle

def nilIdeal (Q : ClassicalSpace V) : Ideal (Poly V) where
  carrier := {p | ∀ x ∈ Q.p, IsNilpotent x → ev x p = 0}
  zero_mem' := fun _ _ _ ↦ map_zero _
  add_mem' := fun {p q} hp hq x hx h ↦ by rw [map_add,hp x hx h,hq x hx h,add_zero]
  smul_mem' := fun a p hp x hx h ↦ by rw [smul_eq_mul,map_mul,hp x hx h,mul_zero]

theorem nilIdeal_zero {y : Module.End ℂ V} (h : ∀ p ∈ nilIdeal Q, ev y p = 0) :
    IsNilpotent y := by
  apply (LinearMap.isNilpotent_iff_charpoly y).mpr
  apply Polynomial.funext
  intro t
  obtain ⟨p,hp⟩ := Stabilizer.FamilyBounds.NilSupport.characteristic V t
  have ha : p - MvPolynomial.C ((Polynomial.X ^ finrank ℂ V).eval t) ∈ nilIdeal Q := by
    intro x _ hx
    rw [map_sub,hp,hx.charpoly_eq_X_pow_finrank,ev,MvPolynomial.eval_C,sub_self]
  have he := h _ ha
  rw [map_sub,hp,ev,MvPolynomial.eval_C,sub_eq_zero] at he
  exact he

namespace Symbols

variable {N : Type} [AddCommGroup N] [Module (Poly V) N]

theorem nil_of_power {n : ℕ} (h : power N (nilIdeal Q) n = ⊥) :
    ∀ x ∈ support Q N, IsNilpotent x := by
  intro x hx
  apply nilIdeal_zero (Q := Q)
  intro p hp
  have he := hx.2 _ (Cycle.power_iff.mp h (Ideal.pow_mem_pow hp n))
  rw [map_pow] at he
  exact IsNilpotent.eq_zero ⟨n,he⟩

variable [Module ℂ N] [IsScalarTower ℂ (Poly V) N]

/-- The uniform exponent comes from the finite type slice ring. -/
theorem power_of_nil (hs : Mixed.OnSlice Q N) (h : ∀ x ∈ support Q N, IsNilpotent x) :
    ∃ n, power N (nilIdeal Q) n = ⊥ := by
  obtain ⟨m,t,u,_⟩ := Affine.descends hs
  have := Affine.finite_type Q
  let : IsNoetherianRing (Affine.RingOf Q) := Algebra.FiniteType.isNoetherianRing ℂ _
  let I := (nilIdeal Q).map (Affine.restrict Q).toRingHom
  have hi : I ≤ (Module.annihilator (Affine.RingOf Q) N).radical := by
    apply radical
    intro e he
    obtain ⟨x,rfl⟩ := (Affine.points Q).surjective e
    have hx : x.val ∈ support Q N := by
      refine ⟨x.prop,fun p hp ↦ ?_⟩
      rw [← Affine.annihilator (Q := Q)] at hp
      exact he _ hp
    change I ≤ RingHom.ker (Affine.evaluate x).toRingHom
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    exact hp _ x.prop (h _ hx)
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hi (Ideal.fg_of_isNoetherianRing I)
  exact ⟨n,(Affine.power_iff (Q := Q) _ n).mp (Cycle.power_iff.mpr hn)⟩

end Symbols

end BMSZ.AC
