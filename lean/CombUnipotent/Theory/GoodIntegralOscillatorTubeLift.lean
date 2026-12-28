import CombUnipotent.Theory.GoodIntegralOscillatorTubeUnit

/-! # All unitary congruences lift to the actual compact subgroup -/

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
variable {E : SiegelGraph.Frame u (Point (Fin n))}

namespace Standard
variable (h : Standard E)
variable (M : MatrixSpace n) (hu : M ∈ Matrix.unitaryGroup (Point (Fin n)) ℂ)

include hu

theorem bijective_diagonal : Function.Bijective (h.diagonal M) := by
  suffices hi : Function.Injective (h.diagonal M) from
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply SiegelBlock.separates v
  intro w
  rw [← h.bilinear M hu,hv,map_zero]

theorem quaternionic (w : R.V) : R.space.J (h.diagonal M w) = h.diagonal M (R.space.J w) := by
  apply sub_eq_zero.mp
  apply SiegelBlock.separates
  intro v
  obtain ⟨v,rfl⟩ := (h.bijective_diagonal M hu).2 v
  rw [map_sub,h.hermitian M hu,h.bilinear M hu,sub_self]

omit hu in
theorem grading (w : R.V) : R.space.S (h.diagonal M w) = h.diagonal M (R.space.S w) := by
  apply h.separate
  · rw [(h.grade _).1,h.first,h.first,(h.grade _).1,Matrix.mulVec_neg]
  rw [(h.grade _).2,h.second,h.second,(h.grade _).2]

theorem lift :
    ∃ k : R.native.K, ∀ w, (rep R k.val).val w = h.diagonal M w := by
  let e := LinearEquiv.ofBijective _ (h.bijective_diagonal M hu)
  have he : e ∈ R.space.realGroup := ⟨h.bilinear M hu,h.quaternionic M hu⟩
  have hk : e ∈ R.space.compactGroup := by
    refine ⟨he,fun w ↦ ?_⟩
    rw [R.space.L_eq_phase_S,R.space.L_eq_phase_S,map_smul]
    exact congrArg (_ • ·) (h.grading M w)
  obtain ⟨a,ha⟩ := R.onto ⟨e,he⟩
  change rep R a = ⟨e,he⟩ at ha
  exact ⟨⟨a,show (rep R a).val ∈ R.space.compactGroup by rw [ha]; exact hk⟩,
    fun w ↦ by change (rep R a).val w = _; rw [ha]; rfl⟩

end Standard
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
