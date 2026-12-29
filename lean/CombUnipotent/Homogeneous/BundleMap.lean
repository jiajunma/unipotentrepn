import CombUnipotent.Homogeneous.AlgebraicBundle
import CombUnipotent.Homogeneous.Transport

/-! # Equivariant linear maps between the fibres of bundles on one orbit -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}
  {C : ∀ i, CoordAlg ℂ (G ⧸ U i)}

namespace Bundle
variable {E F H J : Bundle U r C}

abbrev space (E : Bundle U r C) := Vec E.n
abbrev point (E : Bundle U r C) := G ⧸ U E.base

/-- All the points of the actual orbit, parametrized by the group. -/
def atCoset (E : Bundle U r C) (x : G) : E.point := QuotientGroup.mk x

def basepoint (E : Bundle U r C) : E.point := origin (U E.base)

theorem coset_onto (E : Bundle U r C) : Function.Surjective E.atCoset :=
  QuotientGroup.mk_surjective

theorem base_transport (E : Bundle U r C) (x : G) : x • E.basepoint = E.atCoset x :=
  origin_smul _ _

theorem acts (E : Bundle U r C) (g x : G) (v : E.space) :
    E.action.act (g*x) E.basepoint v = E.action.act g (E.atCoset x) (E.action.act x E.basepoint v) := by
  rw [E.action.mul,E.base_transport]

theorem fibre_onto (E : Bundle U r C) (x : G) :
    Function.Surjective (E.action.act x E.basepoint) := (E.action.fromOrigin x).surjective

theorem fibre_inj (E : Bundle U r C) (x : G) :
    Function.Injective (E.action.act x E.basepoint) := (E.action.fromOrigin x).injective

/-- Regularity on every intersection of charts is proved from equivariance. -/
structure Hom (E F : Bundle U r C) where
  same : E.base = F.base
  app : E.point → E.space →ₗ[ℂ] F.space
  moves : ∀ (g x : G) (v : E.space), app (E.atCoset (g*x)) (E.action.act g (E.atCoset x) v) =
    F.action.act g (F.atCoset x) (app (E.atCoset x) v)

theorem Hom.ext {f g : E.Hom F} (h : ∀ y v, f.app y v = g.app y v) : f = g := by
  have he : f.app = g.app := funext fun y ↦ LinearMap.ext (h y)
  cases f
  cases g
  congr

theorem Hom.transport (f : E.Hom F) (x : G) (v : E.space) :
    f.app (E.atCoset x) (E.action.act x E.basepoint v) =
      F.action.act x F.basepoint (f.app E.basepoint v) := by
  have h := f.moves x 1 v
  rw [mul_one] at h
  exact h

def Hom.id (E : Bundle U r C) : E.Hom E where
  same := rfl
  app _ := LinearMap.id
  moves _ _ _ := rfl

end Bundle

end BMSZ.Homogeneous
