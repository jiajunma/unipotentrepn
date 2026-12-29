import CombUnipotent.AC.TraceDetection
import CombUnipotent.AC.ClassicalReductive
import CombUnipotent.Annihilator.InvariantForm

/-! # The invariant form for the defining representation, including the centre -/

noncomputable section
namespace BMSZ.AC.PowerTraces
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit Symbols
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V}

open ClassicalOrbit LieAlgebra

theorem trace_symmetric (x y : matrixLie Q) :
    traceEquiv Q x y = traceEquiv Q y x :=
  LinearMap.trace_mul_comm ℂ x.val y.val

theorem trace_invariant (x y z : matrixLie Q) :
    traceEquiv Q ⁅x,y⁆ z = traceEquiv Q x ⁅y,z⁆ := by
  change LinearMap.trace ℂ V ((x.val * y.val - y.val * x.val) * z.val) =
    LinearMap.trace ℂ V (x.val * (y.val * z.val - z.val * y.val))
  rw [sub_mul,mul_sub,map_sub,map_sub,← mul_assoc,← mul_assoc,
    LinearMap.trace_mul_comm ℂ (x.val * z.val),← mul_assoc]

/-- Under trace duality a Lie character corresponds to a central element. -/
theorem central_vector (x : matrixLie Q)
    (h : ∀ y z : matrixLie Q, traceEquiv Q x ⁅y,z⁆ = 0) : x ∈ center ℂ (matrixLie Q) := by
  apply (LieModule.mem_maxTrivSubmodule ℂ _ _ x).mpr
  intro y
  rw [← lie_skew]
  apply neg_eq_zero.mpr
  apply (traceEquiv Q).injective
  rw [map_zero]
  exact LinearMap.ext fun z ↦ (trace_invariant x y z).trans (h y z)

/-- Extend each restricted functional to a Lie character. This covers
the orthogonal plane without requiring semisimplicity. -/
theorem central_perfect (x : matrixLie Q) (hx : x ∈ center ℂ (matrixLie Q))
    (h : ∀ y ∈ center ℂ (matrixLie Q), traceEquiv Q x y = 0) : x = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  obtain ⟨χ,hχ,hf⟩ := (data Q).extends_centre (reductive Q) f
  obtain ⟨y,hy⟩ := (traceEquiv Q).surjective χ
  have hc : y ∈ center ℂ (matrixLie Q) := central_vector y fun a b ↦ by
    rw [hy]
    exact hχ a b
  exact (hf x hx).symm.trans ((LinearMap.congr_fun hy x).symm.trans
    ((trace_symmetric y x).trans (h y hc)))

def traceForm (Q : ClassicalSpace V) : (data Q).InvariantForm where
  form := traceEquiv Q
  symm := trace_symmetric
  bracket := trace_invariant
  central := central_perfect

end BMSZ.AC.PowerTraces
