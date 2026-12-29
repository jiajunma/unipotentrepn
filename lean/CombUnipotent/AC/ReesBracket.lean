import CombUnipotent.AC.ReesWords
import CombUnipotent.AC.ReesCommutingImage
import CombUnipotent.AC.SpecialFibre

/-! # The commutative fibre of the word filtration -/

noncomputable section

namespace BMSZ.AC.Saturation.Rees
open Polynomial
open scoped Classical

variable {k R : Type} [Field k] [Ring R] [Algebra k R]
  (U : Submodule k R)

variable (h : 1 ≤ U)

/-- A generator has degree one, including the generator given by the unit. -/
def principal : U →ₗ[k] Reduction (words U) (increasing U h) :=
  (quotient (words U) (increasing U h)).toLinearMap.comp (letter U)

theorem principal_apply (x : U) :
    principal U h x = quotient (words U) (increasing U h) (letter U x) := rfl

theorem principal_one :
    principal U h ⟨1,Submodule.one_le.mp h⟩ = 0 :=
  symbol_parameter (words U) (increasing U h)

variable (hc : ∀ x ∈ U, ∀ y ∈ U, x*y - y*x ∈ U)

include hc in
theorem principal_commute (x y : U) : Commute (principal U h x) (principal U h y) := by
  rw [principal_apply,principal_apply]
  change _ * _ = _ * _
  rw [← sub_eq_zero,← map_mul (quotient (words U) (increasing U h)),
    ← map_mul (quotient (words U) (increasing U h)),← map_sub,quotient_zero]
  refine ⟨letter U ⟨x.val*y.val-y.val*x.val,hc _ x.prop _ y.prop⟩,?_⟩
  rw [pow_one]
  apply Subtype.ext
  change X * monomial 1 (x.val*y.val-y.val*x.val) =
    monomial 1 x.val * monomial 1 y.val - monomial 1 y.val * monomial 1 x.val
  rw [← monomial_one_one_eq_X,monomial_mul_monomial,one_mul,
    monomial_mul_monomial,monomial_mul_monomial,map_sub]

include hc in
theorem commutative : ∀ x y : Reduction (words U) (increasing U h), x*y = y*x := by
  refine AC.Rees.commute_projection (quotient (words U) (increasing U h))
    (quotient_onto _ _) (Set.range (letter U)) (generated U) ?_
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact principal_commute U h hc x y

/-- A local commutative structure with the original quotient operations. -/
@[instance_reducible] def fibreRing (hc : ∀ x ∈ U, ∀ y ∈ U, x*y - y*x ∈ U) :
    CommRing (Reduction (words U) (increasing U h)) :=
  { (inferInstance : Ring _) with mul_comm := commutative U h hc }

def special (hc : ∀ x ∈ U, ∀ y ∈ U, x*y - y*x ∈ U) :
    letI := fibreRing U h hc
    SpecialFibre (parameter (words U) (increasing U h))
      (Reduction (words U) (increasing U h)) :=
  letI := fibreRing U h hc
  ⟨(quotient _ _).toRingHom,quotient_onto _ _,fun p ↦ (quotient_zero _ _ p).symm⟩

end BMSZ.AC.Saturation.Rees
