import CombUnipotent.Theory.GoodIntegralPlaneNative
import CombUnipotent.Theory.GoodIntegralScalarDual

/-! # The compact scalar space before constructing the action -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

/-- A compact model consists of a Fréchet space of smooth compact
sections, without an action of the full group. -/
structure CompactSeed (u : F.Coordinates k) (ψ : u.frame.native.large →* ℂ)
    (E : Type) [AddCommGroup E] [Module ℂ E] [UniformSpace E] where
  compact : E →L[ℂ] C(R.native.K,ℂ)
  inj : Function.Injective compact
  full : FullScalar compact (u.frame.native.large.comap R.native.K.subtype)
    (Extension.restriction R.native.K.subtype (u.frame.native.char ψ))
    (Extension.smooth {d | Direction d})

/-- Restriction to the compact stabilizer removes the nonunitary
absolute value in both quaternionic cases. -/
theorem compact_reciprocal (hψ : Continuous ψ)
    (p : u.frame.native.large.comap R.native.K.subtype) :
    Extension.restriction R.native.K.subtype (u.frame.native.char (reciprocal ψ)) p =
      conj (Extension.restriction R.native.K.subtype (u.frame.native.char ψ) p) := by
  let t := R.native.K.subtype.subgroupComap u.frame.native.large p
  have h : ‖ψ t‖ = 1 :=
    Extension.on_compact u.frame.native.closed_large continuous_subtypeVal hψ p
  have e : reciprocal ψ t = conj (ψ t) := by
    apply mul_left_cancel₀ (isUnit_iff_ne_zero.mp ((Group.isUnit t).map ψ))
    change ψ t * ψ t⁻¹ = _
    rw [← map_mul,mul_inv_cancel,map_one,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
    norm_num
  change u.frame.native.char (reciprocal ψ) t = conj (u.frame.native.char ψ t)
  simp only [NativePlane.char,induce,MonoidHom.mul_apply,e,map_mul,deltaHalf,
    MonoidHom.coe_mk,OneHom.coe_mk,Complex.conj_ofReal]

def dualSeed (S : ScalarSection u ψ L) (hψ : Continuous ψ) :
    CompactSeed u (reciprocal ψ) (opposite L).X where
  compact := conjugateMap S.compact
  inj _ _ e := S.inj (star_injective e)
  full := conjugate_full S.full (compact_reciprocal hψ)

end Directional

end BMSZ.Theory.GoodIntegral
