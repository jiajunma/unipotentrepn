import CombUnipotent.Cayley.Fibres
import CombUnipotent.MYD.MarkedSpan

/-! # Comparison of the bundle rank map with erasing the marks in (9.27) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

open Analysis SYD Moment Moment.Signed

variable {C : ClassicalSpace V} {s : Kind} {xs : DualPart} [FiniteDimensional ℂ V]

namespace KS

open Finsupp

variable {β : Type*} {B : Fibres (atShape C xs)} (hs : RowType C s 0)

/-- The weak class of a single equivariant bundle written in signed coordinates. -/
theorem weak_single (i : B.ι) :
    diagrams hs (B.weak (B.bundle i)) =
      single (fixed hs xs (B.base i)).val (finrank ℂ (B.fibre i) : ℤ) := by
  rw [B.weak_bundle,diagrams,lmapDomain_apply,mapDomain_single]

/-- A family of line bundles with the marks of Definition 9.3. Different
members of the family may have the same underlying orbit or even the same mark. -/
structure Lines (B : Fibres (atShape C xs)) (β : Type*) where
  line : β → B.ι
  mark : β → ILS.MarkedPoint
  rank : ∀ i, finrank ℂ (B.fibre (line i)) = 1
  underlying : ∀ i, (fixed hs xs (B.base (line i))).val = MYD.forgetPoint (mark i)

namespace Lines

variable {hs} (L : Lines hs B β)

def marked : (β →₀ ℤ) →ₗ[ℤ] ILS.MarkedCycle := lmapDomain ℤ ℤ L.mark

def realized : (β →₀ ℤ) →ₗ[ℤ] B.K := linearCombination ℤ (B.bundle ∘ L.line)

/-- Rank, passage to signed diagrams and the integral marked cycle
calculus give the same homomorphism. -/
theorem forget :
    (diagrams hs).comp (B.weak.comp L.realized) = MYD.forget.comp L.marked := by
  apply lhom_ext
  intro i n
  rw [comp_apply,comp_apply,comp_apply,realized,linearCombination_single,
    Function.comp_apply,map_smul,map_smul,weak_single,L.rank,L.underlying,Nat.cast_one,
    marked,lmapDomain_apply,mapDomain_single,MYD.forget,lmapDomain_apply,mapDomain_single,
    Finsupp.smul_single,smul_eq_mul,mul_one]

theorem forget_apply (m : β →₀ ℤ) :
    diagrams hs (B.weak (L.realized m)) = MYD.forget (L.marked m) :=
  LinearMap.congr_fun L.forget m

end Lines

end KS

end BMSZ.Cayley
