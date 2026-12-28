import CombUnipotent.Theory.SiegelSymUnitaryLift

/-! # Exhaustion of unitary congruences -/

noncomputable section

namespace BMSZ.Theory.SiegelSymGeometry
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open ClassicalGroup.Family.SiegelFactors
open SiegelSymSpectrum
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

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace GradeBasis
variable (e : GradeBasis R n)
variable (u : F.Coordinates k)

theorem realize (M : MatrixSpace n) (hu : M ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ a, e.rotation u a = M := by
  obtain ⟨a,ha⟩ := (e.standard u).lift M hu
  have hb (v : R.V) : e.lower ((rep R a.val).val v) = Mᴴ *ᵥ e.lower v := by
    rw [ha]
    exact (e.standard u).second M v
  have he : e.bottom u a⁻¹ = Mᴴ := by
    apply Matrix.ext
    intro i j
    rw [bottom,(e.frame u).entry]
    change e.lower ((rep R a.val⁻¹⁻¹).val _) i = _
    rw [inv_inv,hb,e.basis_lower,Matrix.mulVec_single_one]
    rfl
  exact ⟨a⁻¹,by rw [rotation,he,Matrix.conjTranspose_conjTranspose]⟩

theorem congruences (M : MatrixSpace n) (hu : M ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ a, ∀ x, e.Z u (x*a) = Mᵀ * e.Z u x * M := by
  obtain ⟨a,rfl⟩ := e.realize u M hu
  exact ⟨a,e.rotated u a⟩

end GradeBasis

end BMSZ.Theory.SiegelSymGeometry
