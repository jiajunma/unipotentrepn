import CombUnipotent.Theory.GoodIntegralOscillatorTubeGenerated

/-! # Detecting a nonzero vector by one rotated highest vector -/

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

def transform (b : Bool) (M : MatrixSpace n) (p : Polynomials n) :=
  Motion.apply (tensor (orientMatrix b M)) p

def transforms (b : Bool) (p : Polynomials n) :=
  Submodule.span ℂ {q | ∃ M ∈ Matrix.unitaryGroup (Point (Fin n)) ℂ, transform b M p = q}

theorem generated_map (h : D.ViaCongruence) (b : Bool) (a : ℤ) (p : Polynomials n) :
    generated L (D.embed b a p) ≤ (transforms b p).map (D.embed b a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  obtain ⟨M,hu,hm⟩ := h k
  change L.τ k.val (D.embed b a p) ∈ _
  rw [D.pullback_matrix b a p k M hm]
  apply Submodule.smul_mem
  exact ⟨_,Submodule.subset_span ⟨M,hu,rfl⟩,rfl⟩

theorem skew_transforms (b : Bool) {p : Polynomials n} (hp : Alternating p) :
    transforms b p ≤ skewSpace n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨M,_,rfl⟩
  exact Motion.skew _ hp

theorem detects {b : Bool} {p q : Polynomials n} (hq : q ∈ transforms b p) (hn : q ≠ 0) :
    ∃ M ∈ Matrix.unitaryGroup (Point (Fin n)) ℂ, pairing p (transform b M q) ≠ 0 := by
  by_contra! he
  have hz : ∀ r ∈ transforms b p, pairing r q = 0 := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨M,hu,rfl⟩ := hw
      have ht : Mᴴ ∈ Matrix.unitaryGroup (Point (Fin n)) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        change Mᴴ * (Mᴴ)ᴴ = 1
        rw [Matrix.conjTranspose_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff'.mp hu
      rw [transform,transpose_tensor,opposite_matrix]
      exact he _ ht
    | zero => exact zero_left _
    | add _ _ _ _ h₁ h₂ => rw [add_left,h₁,h₂,add_zero]
    | smul c _ _ h₁ => rw [smul_left,h₁,mul_zero]
  exact Fischer.nonzero hn (hz _ hq)

end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
