import CombUnipotent.Homogeneous.BasisEvaluation

/-! # Gluing the polynomial columns into local frames on the orbit -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {G : Type} [Group G] {U : Subgroup G} {B : CoordAlg ℂ G}
  {C : CoordAlg ℂ (G ⧸ U)} {n m k : ℕ}

variable {ι : Type} {r : G → ι → ℂ} {ρ : U →* Module.End ℂ (Vec n)}

/-- Equivariant transport to the fibre over xU. -/
def FibreAction.fromOrigin (E : FibreAction U n) (x : G) : Vec n ≃ₗ[ℂ] Vec n :=
  { E.act x (origin U) with
    invFun := E.act x⁻¹ x
    left_inv := fun v ↦ by
      have h := E.cancel x (origin U) v
      rw [origin_smul] at h
      exact h
    right_inv := fun v ↦ by
      have h := E.cancel_inv x (origin U) v
      rw [origin_smul] at h
      exact h }

namespace OpenBasis
variable {y : G ⧸ U} (b : OpenBasis B C ρ y)

def basisEquiv {x : G} (hx : b.cut.val x ≠ 0) : Vec n ≃ₗ[ℂ] Vec n :=
  { b.value x with
    invFun := b.inverse x
    left_inv := b.inverse_value hx
    right_inv := b.value_inverse hx }

/-- Independence of the lift holds even where the columns are dependent. -/
theorem lift_independent {x z : G} (he : (x : G ⧸ U) = z) (v : Vec n) :
    (inducedAction ρ).act x (origin U) (b.value x v) =
      (inducedAction ρ).act z (origin U) (b.value z v) := by
  let u : U := ⟨x⁻¹*z,QuotientGroup.eq.mp he⟩
  have hu : x*u.val = z := mul_inv_cancel_left _ _
  rw [← hu,induced_product,b.shift]

def chart (t : G ⧸ U) : Vec n ≃ₗ[ℂ] Vec n :=
  if h : b.cut.val (QuotientGroup.mk (representative t)) ≠ 0 then
    (b.basisEquiv (x := representative t) h).trans ((inducedAction ρ).fromOrigin (representative t))
  else LinearEquiv.refl _ _

theorem chart_apply {x : G} (hx : b.cut.val x ≠ 0) (v : Vec n) :
    b.chart x v = (inducedAction ρ).act x (origin U) (b.value x v) := by
  rw [chart,dite_eq_left (by rwa [coset_rep])]
  exact b.lift_independent (coset_rep _) v

theorem chart_inverse {x : G} (hx : b.cut.val x ≠ 0) (v : Vec n) :
    (b.chart x).symm ((inducedAction ρ).act x (origin U) v) = b.inverse x v := by
  apply (b.chart x).injective
  rw [LinearEquiv.apply_symm_apply,b.chart_apply hx,b.value_inverse hx]

end OpenBasis

end BMSZ.Homogeneous
