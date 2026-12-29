import CombUnipotent.Homogeneous.InducedFrame

/-! # Regular frames and their inverses on the lifts of a chart -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {G : Type} [Group G] {U : Subgroup G} {B : CoordAlg ℂ G}
  {C : CoordAlg ℂ (G ⧸ U)} {n m k : ℕ}

variable {ι : Type} {r : G → ι → ℂ} {ρ : U →* Module.End ℂ (Vec n)}

namespace OpenBasis
variable {y : G ⧸ U} (b : OpenBasis B C ρ y)

def value (x : G) := Matrix.mulVecLin (b.matrix.map (evalAt B x))

def inverse (x : G) := Matrix.mulVecLin ((b.matrix.map (evalAt B x))⁻¹)

theorem value_regular (x : G) : RegFamily B b.value x :=
  evaluated_regular b.matrix x

theorem inv_regular {x : G} (hx : b.cut.val x ≠ 0) : RegFamily B b.inverse x :=
  inverse_regular b.matrix (b.det x hx)

theorem nonsingular {x : G} (hx : b.cut.val x ≠ 0) :
    IsUnit (b.matrix.map (evalAt B x)).det := by
  change IsUnit ((evalAt B x).mapMatrix b.matrix).det
  rw [← AlgHom.map_det,isUnit_iff_ne_zero]
  exact b.det x hx

theorem value_inverse {x : G} (hx : b.cut.val x ≠ 0) (v : Vec n) :
    b.value x (b.inverse x v) = v := by
  rw [value,inverse,← LinearMap.comp_apply,← Matrix.mulVecLin_mul,Matrix.mul_nonsing_inv _ (b.nonsingular hx),
    Matrix.mulVecLin_one]
  rfl

theorem inverse_value {x : G} (hx : b.cut.val x ≠ 0) (v : Vec n) :
    b.inverse x (b.value x v) = v := by
  rw [value,inverse,← LinearMap.comp_apply,← Matrix.mulVecLin_mul,Matrix.nonsing_inv_mul _ (b.nonsingular hx),
    Matrix.mulVecLin_one]
  rfl

theorem shift (x : G) (u : U) (v : Vec n) :
    ρ u (b.value (x*u.val) v) = b.value x v := by
  have hh := congrArg (fun M ↦ Matrix.mulVecLin M v) (b.covariant x u)
  rw [Matrix.mulVecLin_mul,LinearMap.mulVecLin_toMatrix'] at hh
  exact hh

end OpenBasis

end BMSZ.Homogeneous
