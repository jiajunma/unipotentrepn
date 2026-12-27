import CombUnipotent.Analysis.IntegralCycleFamilyNilInvariant

/-! # Polynomial separation of the nilpotent cone -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace NilSupport

variable (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The characteristic polynomial, evaluated at a scalar, is a polynomial
function on the space of all matrices. -/
theorem characteristic (t : ℂ) :
    ∃ p : Poly V, ∀ x : Module.End ℂ V, ev x p = x.charpoly.eval t := by
  let Z := algebraMap ℂ (Module.End ℂ V) t
  let σ : Poly V →ₐ[ℂ] Poly V :=
    MvPolynomial.aeval (fun a : Coordinate V ↦ MvPolynomial.C (a Z) - MvPolynomial.X a)
  obtain ⟨p,hp⟩ := Moment.minor (LinearMap.id : Module.End ℂ V) LinearMap.id
  refine ⟨σ p,fun x ↦ ?_⟩
  have he (q : Poly V) : ev x (σ q) = ev (Z-x) q := by
    induction q using MvPolynomial.induction_on with
    | C c => simp [σ,ev]
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
    | mul_X p a hp =>
      rw [map_mul,map_mul,hp,map_mul]
      simp only [σ,MvPolynomial.aeval_X,map_sub,ev,MvPolynomial.eval_X,MvPolynomial.eval_C]
  rw [he,hp,LinearMap.eval_charpoly,LinearMap.id_comp,LinearMap.comp_id]

variable {V}

/-- The characteristic polynomial separates the nilpotent cone from
every other matrix, including in dimension zero. -/
theorem nilpotent {x : Module.End ℂ V} (h : ∀ p : Poly V, ev 0 p = 0 →
    (∀ (g : V ≃ₗ[ℂ] V) y, ev (g.conj y) p = ev y p) → ev x p = 0) :
    x ^ finrank ℂ V = 0 := by
  have he : x.charpoly = (0 : Module.End ℂ V).charpoly := by
    apply _root_.Polynomial.funext
    intro t
    obtain ⟨p,hp⟩ := characteristic V t
    have hz := h (p - MvPolynomial.C (ev 0 p))
      (by rw [map_sub,ev,MvPolynomial.eval_C,sub_self])
      (fun g y ↦ by rw [map_sub,map_sub,hp (g.conj y),hp y,LinearEquiv.charpoly_conj]
                    simp only [ev,MvPolynomial.eval_C])
    rw [map_sub] at hz
    have hc : ev x (MvPolynomial.C (ev 0 p)) = ev 0 p := MvPolynomial.eval_C _
    rw [hc,hp,hp] at hz
    exact sub_eq_zero.mp hz
  have hχ := LinearMap.aeval_self_charpoly x
  rwa [he,LinearMap.charpoly_zero,map_pow,_root_.Polynomial.aeval_X] at hχ

end NilSupport

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
