import CombUnipotent.Theory.GoodIntegralOscillatorTubeCharacter

/-! # The skew quotient in compact coordinates of the isotropic plane -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum

namespace GradeBasis
variable (e : GradeBasis R n)
variable (u : F.Coordinates k)

variable (x : R.native.K)

def top := (e.frame u).block e.upper x.val
def bottom := (e.frame u).block e.lower x.val

def Z := e.top u x * (e.bottom u x)⁻¹

theorem lower_unit : IsUnit (e.bottom u x).det := by
  rw [bottom,e.character]
  have hn : Quat.det R x ≠ 0 := norm_ne_zero_iff.mp ((Quat.unitary x).trans_ne one_ne_zero)
  exact (isUnit_iff_ne_zero.mpr hn).inv

theorem quotient : e.top u x = e.Z u x * e.bottom u x := by
  rw [Z,mul_assoc,Matrix.nonsing_inv_mul _ (e.lower_unit u x),mul_one]

def translate (v : Vec n) : R.V :=
  (rep R x.val⁻¹).val ((e.frame u).basis ((e.bottom u x)⁻¹ *ᵥ v)).val

theorem project (T : R.V →ₗ[ℂ] Vec n) (v : Vec n) :
    T (e.translate u x v) = ((e.frame u).block T x.val * (e.bottom u x)⁻¹) *ᵥ v := by
  rw [← Matrix.mulVec_mulVec,SiegelGraph.Frame.block,LinearMap.toMatrix'_mulVec]
  rfl

theorem positive (v : Vec n) : e.lower (e.translate u x v) = v := by
  rw [e.project]
  change (e.bottom u x * (e.bottom u x)⁻¹) *ᵥ v = _
  rw [Matrix.mul_nonsing_inv _ (e.lower_unit u x),Matrix.one_mulVec]

theorem negative_part (v : Vec n) : e.upper (e.translate u x v) = e.Z u x *ᵥ v :=
  e.project u x _ v

theorem isotropic (v w : Vec n) :
    e.Z u x *ᵥ v ⬝ᵥ w + v ⬝ᵥ e.Z u x *ᵥ w = 0 := by
  have he : R.space.B (e.translate u x v) (e.translate u x w) = 0 := by
    unfold translate
    rw [(rep R x.val⁻¹).prop.1]
    exact (nativeFrame u.frame.native).null _ (Subtype.prop _) _ (Subtype.prop _)
  rw [e.pairing,e.positive,e.positive,e.negative_part,e.negative_part] at he
  exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

theorem skew (i j : Point (Fin n)) : e.Z u x i j = -e.Z u x j i := by
  have h := e.isotropic u x (Pi.single j 1) (Pi.single i 1)
  simp only [Matrix.mulVec_single_one,single_dotProduct,dotProduct_single,
    mul_one,one_mul] at h
  exact eq_neg_of_add_eq_zero_left h

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
