import CombUnipotent.Theory.GoodIntegralOscillatorTubeRotationMatrix
import CombUnipotent.Theory.GoodIntegralOscillatorMotionDual

/-! # Compact congruences and adjoints in both orientations -/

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
open Motion
namespace Picture
variable (D : Picture B n)

/-- All compact translations come from unitary congruence. -/
def ViaCongruence : Prop :=
  ∀ k : R.native.K, ∃ M ∈ Matrix.unitaryGroup (Point (Fin n)) ℂ, ∀ x,
    D.coords (x*k) = Mᵀ * D.coords x * M

def orientMatrix (b : Bool) (M : MatrixSpace n) (i j) := star b (M i j)

theorem opposite_matrix (b : Bool) (M : MatrixSpace n) :
    opposite (orientMatrix b M) = orientMatrix b Mᴴ := by
  funext i j
  cases b <;> rfl

theorem pullback_matrix (b : Bool) (a : ℤ) (p : Polynomials n) (k : R.native.K)
    (M : MatrixSpace n) (hk : ∀ x, D.coords (x*k) = Mᵀ * D.coords x * M) :
    L.τ k.val (D.embed b a p) = star b (Quat.det R k) ^ (-a - (n:ℤ)) •
      D.embed b a (Motion.apply (tensor (orientMatrix b M)) p) := by
  apply D.pullback b a p k (orientMatrix b M)
  intro x
  rintro ⟨i,j⟩
  have hz : D.Z (x*k) (i,j) = substitute (tensor M) (D.Z x) (i,j) :=
    (congrArg (fun T ↦ T i j) (hk x)).trans (D.coordinates x _ i j).symm
  cases b
  · exact hz
  exact (congrArg conj hz).trans (substitute_bar _ _ _)

theorem stable_matrix (h : D.Congruences) (b : Bool) (a : ℤ) (M : MatrixSpace n)
    (hu : M ∈ Matrix.unitaryGroup (Point (Fin n)) ℂ) {V : Submodule ℂ L.X}
    (hv : Stable L V) {p : Polynomials n} (hp : D.embed b a p ∈ V) :
    D.embed b a (Motion.apply (tensor (orientMatrix b M)) p) ∈ V := by
  obtain ⟨k,hk⟩ := h M hu
  have ht := hv k _ hp
  rw [D.pullback_matrix b a p k M hk] at ht
  have hn : Quat.det R k ≠ 0 := norm_ne_zero_iff.mp ((Quat.unitary k).trans_ne one_ne_zero)
  have hb : star b (Quat.det R k) ≠ 0 := by cases b <;> simp [star,hn]
  exact (V.smul_mem_iff (zpow_ne_zero _ hb)).mp ht

end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
