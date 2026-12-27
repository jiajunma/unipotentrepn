import CombUnipotent.Analysis.IntegralMomentRank
import Mathlib.RingTheory.Support
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Support of graded quotients of the commutative theta lift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit
open scoped Classical TensorProduct

namespace Moment
open LinearMap Module

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
variable {Φ C M : Type*}
  [AddCommGroup C] [Module ℂ C] [Module (Poly V) C]
  [AddCommGroup M] [Module ℂ M] [Module (Poly V) M]
  {a : Φ → V →ₗ[ℂ] W} {b : Φ → W →ₗ[ℂ] V}
  {e : C →ₗ[ℂ] (Φ → ℂ)} {p : C ⊗[ℂ] U →ₗ[ℂ] M}

/-- Polynomial functions on the joint space, the moment action, and a
quotient of their tensor with the previous module. Further relations,
including balancing over the other moment map, are allowed. -/
structure Graded (a : Φ → V →ₗ[ℂ] W) (b : Φ → W →ₗ[ℂ] V)
    (e : C →ₗ[ℂ] (Φ → ℂ)) (p : C ⊗[ℂ] U →ₗ[ℂ] M) : Prop where
  functions : Function.Injective e
  pull : ∀ F c t, e ((F : Poly V) • c) t = ev ((b t).comp (a t)) F * e c t
  onto : Function.Surjective p
  act : ∀ F c u, p (((F : Poly V) • c) ⊗ₜ[ℂ] u) = F • p (c ⊗ₜ[ℂ] u)

theorem Graded.zero (g : Graded a b e p) (F : Poly V)
    (hF : ∀ t, ev ((b t).comp (a t)) F = 0) : F ∈ Module.annihilator (Poly V) M := by
  have h (c : C) : F • c = 0 := by
    apply g.functions
    funext t
    rw [g.pull,hF,zero_mul,map_zero,Pi.zero_apply]
  apply Module.mem_annihilator.mpr
  intro m
  obtain ⟨z,rfl⟩ := g.onto m
  induction z using TensorProduct.inductionOn with
  | tmul c u => rw [← g.act,h,TensorProduct.zero_tmul,map_zero]
  | add x y hx hy => rw [map_add,smul_add,hx,hy,add_zero]

def point (x : Module.End ℂ V) : PrimeSpectrum (Poly V) :=
  ⟨RingHom.ker (ev x),RingHom.ker_isPrime (ev x)⟩

omit [Module ℂ M] in
theorem outside (x : Module.End ℂ V) (F : Poly V)
    (h : F ∈ Module.annihilator (Poly V) M) (hx : ev x F = 1) :
    point x ∉ Module.support (Poly V) M := by
  intro hp
  have he : ev x F = 0 :=
    RingHom.mem_ker.mp (Module.annihilator_le_of_mem_support hp h)
  exact one_ne_zero (hx.symm.trans he)

theorem Graded.rank_bound [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (g : Graded a b e p) {x : Module.End ℂ V} (hx : point x ∈ Module.support (Poly V) M) :
    finrank ℂ x.range ≤ finrank ℂ W := by
  by_contra! h
  obtain ⟨F,hF,he⟩ := separate x
  exact outside x F (g.zero F fun t ↦ he _ ((rank_through (a t) (b t)).trans_lt h)) hF hx

end Moment

end BMSZ.Analysis.SectionTen
