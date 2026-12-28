import CombUnipotent.Theory.GoodIntegralOscillatorTubeDefining
import CombUnipotent.Theory.SiegelBlockReal

/-! # Adapted Gram matrices on the quaternionic orthogonal space -/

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
abbrev Vec (n : ℕ) := Point (Fin n) → ℂ
abbrev MatrixSpace (n : ℕ) := Matrix (Point (Fin n)) (Point (Fin n)) ℂ
variable {E : SiegelGraph.Frame u (Point (Fin n))}

/-- The two grades, the symmetric complex form and its companion
sesquilinear form. The two scalar normalizations may be chosen separately. -/
structure Standard (E : SiegelGraph.Frame u (Point (Fin n))) where
  scale : ℂ
  phase : ℂ
  form : ∀ v w, R.space.B v w = scale * (E.top v ⬝ᵥ E.bottom w + E.bottom v ⬝ᵥ E.top w)
  dual : ∀ v w, R.space.B v (R.space.J w) =
    phase * (E.top v ⬝ᵥ Star.star (E.top w) - E.bottom v ⬝ᵥ Star.star (E.bottom w))
  grade : ∀ v, E.top (R.space.S v) = -E.top v ∧ E.bottom (R.space.S v) = E.bottom v

namespace Standard
variable (h : Standard E)

include E in
theorem dimension : finrank ℂ R.V = finrank ℂ (Vec n × Vec n) := by
  have he : finrank ℂ R.V = R.sig.dim := by
    rw [← R.space.gradingSignature_sum,R.native.matched.signature]
    rfl
  rw [he,Module.finrank_prod,E.basis.finrank_eq,← two_mul,u.frame.native.dim_X]

include h in
theorem bijective : Function.Bijective (E.top.prod E.bottom) := by
  have hi : Function.Injective (E.top.prod E.bottom) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hu : E.top v = 0 := congrArg Prod.fst hv
    have hl : E.bottom v = 0 := congrArg Prod.snd hv
    apply SiegelBlock.separates v
    intro w
    rw [h.form,hu,hl]
    simp
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (dimension (E := E))).mp hi⟩

def split : R.V ≃ₗ[ℂ] (Vec n × Vec n) :=
  LinearEquiv.ofBijective (E.top.prod E.bottom) h.bijective

theorem separate {v w : R.V} (hu : E.top v = E.top w) (hl : E.bottom v = E.bottom w)
    (h : Standard E) : v = w :=
  h.split.injective (Prod.ext hu hl)

end Standard
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
