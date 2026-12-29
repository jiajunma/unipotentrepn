import CombUnipotent.Homogeneous.AssociatedRegular
import CombUnipotent.Homogeneous.ClosedStabilizer

/-! # Algebraicity of the full stabilizer action on a bundle fibre -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {G : Type} [Group G] {U : Subgroup G} {B : CoordAlg ℂ G}
  {C : CoordAlg ℂ (G ⧸ U)} {n m k : ℕ}

variable {ι : Type} {r : G → ι → ℂ} {ρ : U →* Module.End ℂ (Vec n)}

def FibreAction.isotropy (E : FibreAction U n) : U →* Module.End ℂ (Vec n) where
  toFun u := E.act u.val (origin U)
  map_one' := LinearMap.ext (E.one _)
  map_mul' u v := by
    apply LinearMap.ext
    intro w
    change E.act (u.val*v.val) (origin U) w = _
    rw [E.mul,stabilizer_fixes]
    rfl

theorem induced_isotropy (ρ : U →* Module.End ℂ (Vec n)) :
    (inducedAction ρ).isotropy = ρ := by
  exact MonoidHom.ext (induced_origin ρ)

namespace FibreAtlas
variable {E : FibreAction U n} (L : FibreAtlas (symbols r) C E)

include L in
/-- Restrict the action matrix at the base point to the full stabilizer.
The remaining frame at the base point is a constant linear map. -/
theorem isotropy_regular (u : U) :
    RegFamily (symbols (fun t : U ↦ r t.val)) (fun t ↦ E.isotropy t) u := by
  let o := origin U
  have he (t : U) : (t.val : G ⧸ U) = o := by
    rw [← origin_smul]
    exact stabilizer_fixes _
  have h := L.forward_regular o u.val (by rw [he]; exact L.center _)
  have hh := RegFamily.pull (y := u) h (restrict_regular r (fun t : U ↦ t.val))
  have hm : (fun t : U ↦ (L.frame o o).toLinearMap ∘ₗ L.forward o t.val) =
      (fun t ↦ E.isotropy t) := by
    funext t
    apply LinearMap.ext
    intro v
    simp only [forward,he,comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
    rfl
  rw [← hm]
  exact (RegFamily.const _ _ _).comp hh

include L in
theorem polynomial_isotropy (q : QuotientCoords U C (symbols r)) :
    PolynomialAction (symbols (fun u : U ↦ r u.val)) E.isotropy := by
  have hg := q.stabilizer
  have := hg.finite
  intro v l
  exact polynomial_of_regular hg.points (fun u ↦ L.isotropy_regular u v l)

end FibreAtlas

end BMSZ.Homogeneous
