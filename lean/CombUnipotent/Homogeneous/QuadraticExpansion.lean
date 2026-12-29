import CombUnipotent.Homogeneous.CoverRegular

/-! # The matrix and vacuum terms of a regular function on a classical cover -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open OrbitFibre
open ClassicalSpace.PolarOrbit.Infinitesimal Graded

/-- Regular functions on the cover have degree at most one in the vacuum
coordinate after reducing its square. No uniqueness of the expansion is required. -/
def QuadraticExpansion (s : Cover G C) (f : G → ℂ) : Prop :=
  ∃ A B : Moment.Poly V, ∀ g, f g = ev (s.rep g).toLinearMap A +
    s.vacuum g * ev (s.rep g).toLinearMap B

namespace QuadraticExpansion

variable {f h : G → ℂ}

theorem matrix (A : Moment.Poly V) :
    QuadraticExpansion s (fun g ↦ ev (s.rep g).toLinearMap A) :=
  ⟨A,0,fun _ ↦ by rw [map_zero,mul_zero,add_zero]⟩

theorem vacuum (s : Cover G C) : QuadraticExpansion s s.vacuum :=
  ⟨0,1,fun _ ↦ by rw [map_zero,map_one,mul_one,zero_add]⟩

theorem add (hf : QuadraticExpansion s f) (hh : QuadraticExpansion s h) :
    QuadraticExpansion s (fun g ↦ f g + h g) := by
  obtain ⟨A,B,h₁⟩ := hf
  obtain ⟨P,Q,h₂⟩ := hh
  refine ⟨A+P,B+Q,fun g ↦ ?_⟩
  simp only [h₁,h₂,map_add]
  ring

theorem mul (hs : AC.ClassicalCover s) (hf : QuadraticExpansion s f)
    (hh : QuadraticExpansion s h) : QuadraticExpansion s (fun g ↦ f g * h g) := by
  obtain ⟨r,hr⟩ := hs.square
  obtain ⟨A,B,h₁⟩ := hf
  obtain ⟨P,Q,h₂⟩ := hh
  refine ⟨A*P+r*B*Q,A*Q+B*P,fun g ↦ ?_⟩
  simp only [h₁,h₂,map_add,map_mul,hr]
  ring

theorem inverse [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) :
    QuadraticExpansion s (fun g ↦ s.vacuum g⁻¹) := by
  obtain ⟨P,hP⟩ := hs.square
  let Q := MvPolynomial.rename (fun l : Coordinate V ↦ l.comp (C.bilAdjoint C)) P
  refine ⟨0,Q,fun g ↦ ?_⟩
  have h : ev (s.rep g).toLinearMap Q = ev (s.rep g⁻¹).toLinearMap P := by
    unfold Q
    rw [inverse_adjoint,ev,MvPolynomial.eval_rename]
    rfl
  rw [h,hP,map_zero,zero_add,sq,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]

end QuadraticExpansion

end BMSZ.Homogeneous
