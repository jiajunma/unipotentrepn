import CombUnipotent.Theory.SiegelSymTwistCompact

/-! # The integral index of a compact character extension -/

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
open GradeBasis
open SiegelCharacter (determinant sign)
open SiegelFrobenius (weight)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

def Index (u : F.Coordinates k) (ψ : u.frame.native.large →* ℂ) (m : ℤ) : Prop :=
  ∃ χ : R.native.K →* ℂ, Continuous χ ∧
    (∀ b : intersection u, ψ (inside u b) = χ b.val) ∧
    ∀ x, χ x ^ 4 = delta R x ^ m

namespace Index

variable {m : ℤ}

theorem trivial : Index u 1 0 :=
  ⟨1,continuous_const,fun _ ↦ rfl,fun _ ↦ by simp⟩

theorem realize {α : ℕ} (h : Index u ψ α) :
    ∃ T : Twist u ψ, ∀ x, T.χ x ^ 4 = delta R x ^ α := by
  obtain ⟨χ,hc,he,hm⟩ := h
  exact ⟨⟨χ,hc,fun b ↦ (inducing _ b).trans (he b)⟩,fun x ↦
    (hm x).trans (zpow_natCast _ _)⟩

theorem other (h : Index u ψ m) (e : GradeBasis R n) :
    Index u (ψ * sign u.frame.native) (m+2) := by
  obtain ⟨χ,hc,he,hm⟩ := h
  refine ⟨χ * Quat.det R,hc.mul (Quat.continuous _),?_,?_⟩
  · intro b
    rw [MonoidHom.mul_apply,MonoidHom.mul_apply,orientation e,he]
  intro x
  rw [MonoidHom.mul_apply,mul_pow,hm,zpow_add₀ (Picture.monoid_ne _ _),zpow_ofNat,
    delta_apply,← pow_mul]

theorem translate (h : Index u ψ m) (e : GradeBasis R n) (t : ℤ) :
    Index u ψ (m+4*t) := by
  obtain ⟨χ,hc,he,hm⟩ := h
  have hc' : Continuous (delta R) := by
    change Continuous (fun x ↦ delta R x)
    simp only [delta_apply]
    exact (Quat.continuous R).pow _
  refine ⟨χ * SiegelFourier.power (delta R) t,hc.mul (SiegelFourier.cont _ hc' t),?_,?_⟩
  · intro b
    change _ = χ b.val * delta R b.val ^ t
    rw [e.delta_trivial u b.val b.prop,one_zpow,mul_one,he]
  intro x
  change (χ x * delta R x ^ t)^4 = _
  rw [mul_pow,hm,zpow_add₀ (Picture.monoid_ne _ _),mul_comm (4:ℤ) t,
    zpow_mul,zpow_ofNat]

theorem quartic (h : Index u ψ m) (e : GradeBasis R n) (hm : m % 2 = 1) :
    Index u ψ 1 ∨ Index u ψ 3 := by
  have hr := h.translate e (-(m/4))
  rcases (show m + 4 * (-(m/4)) = 1 ∨ m + 4 * (-(m/4)) = 3 by omega) with he|he
  · exact .inl (he ▸ hr)
  exact .inr (he ▸ hr)

end Index

end BMSZ.Theory.SiegelSymGeometry
