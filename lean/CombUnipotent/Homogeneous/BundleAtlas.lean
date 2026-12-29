import CombUnipotent.Homogeneous.CosetAction
import CombUnipotent.Homogeneous.Datum

/-! # Equivariant algebraic bundles in principal open charts -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {G : Type} [Group G] {U : Subgroup G} {B : CoordAlg ℂ G}
  {C : CoordAlg ℂ (G ⧸ U)} {n m k : ℕ}

/-- The fibres have been identified set-theoretically with a fixed vector
space. No regularity of these auxiliary identifications is required. -/
structure FibreAction (U : Subgroup G) (n : ℕ) where
  act : G → G ⧸ U → Module.End ℂ (Vec n)
  one : ∀ y v, act 1 y v = v
  mul : ∀ g h y v, act (g*h) y v = act g (h • y) (act h y v)

namespace FibreAction

variable (E : FibreAction U n)

theorem cancel (g : G) (y : G ⧸ U) (v : Vec n) :
    E.act g⁻¹ (g • y) (E.act g y v) = v := by
  rw [← E.mul,inv_mul_cancel,E.one]

theorem cancel_inv (g : G) (y : G ⧸ U) (v : Vec n) :
    E.act g y (E.act g⁻¹ (g • y) v) = v := by
  simpa using E.cancel g⁻¹ (g • y) v

/-- The action matrix in a fixed pair of charts, with both arguments varying. -/
def inCharts (L : G ⧸ U → G ⧸ U → Vec n ≃ₗ[ℂ] Vec n) (y z : G ⧸ U)
    (p : G × (G ⧸ U)) : Module.End ℂ (Vec n) :=
  (L z (p.1 • p.2)).symm.toLinearMap ∘ₗ E.act p.1 p.2 ∘ₗ (L y p.2).toLinearMap

end FibreAction

/-- One chart at every point. Only values on the specified principal open
are used. Joint regularity includes the changes of frame at the identity. -/
structure FibreAtlas (B : CoordAlg ℂ G) (C : CoordAlg ℂ (G ⧸ U)) (E : FibreAction U n) where
  cut : G ⧸ U → C
  center : ∀ y, (cut y).val y ≠ 0
  frame : G ⧸ U → G ⧸ U → Vec n ≃ₗ[ℂ] Vec n
  regular : ∀ y z (g : G) t, (cut y).val t ≠ 0 → (cut z).val (g • t) ≠ 0 →
    RegFamily (productRing B C) (E.inCharts frame y z) (g,t)

namespace FibreAtlas
variable {E : FibreAction U n} (L : FibreAtlas B C E)

def change (y z t : G ⧸ U) : Module.End ℂ (Vec n) :=
  (L.frame z t).symm.toLinearMap ∘ₗ (L.frame y t).toLinearMap

theorem change_self (y t : G ⧸ U) (v : Vec n) : L.change y y t v = v :=
  (L.frame y t).symm_apply_apply v

theorem change_comp (y z w t : G ⧸ U) (v : Vec n) :
    L.change z w t (L.change y z t v) = L.change y w t v := by
  simp [change]

theorem change_regular {y z t : G ⧸ U} (hy : (L.cut y).val t ≠ 0)
    (hz : (L.cut z).val t ≠ 0) : RegFamily C (L.change y z) t := by
  have h := L.regular y z 1 t hy (by rwa [one_smul])
  have he : (fun x ↦ E.inCharts L.frame y z (1,x)) = L.change y z := by
    funext x
    apply LinearMap.ext
    intro v
    simp [FibreAction.inCharts,change,E.one]
  rw [← he]
  exact h.pull ((RegularPull.const C B 1).pair (RegularPull.id C))

end FibreAtlas

end BMSZ.Homogeneous
