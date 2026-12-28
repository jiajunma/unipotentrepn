import CombUnipotent.Theory.SiegelComponentSplit

/-! # Characterization of sections supported on the first component -/

noncomputable section

namespace BMSZ.Theory.SiegelComponent
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} (B : ScalarSection u ψ L)

variable (hc : Continuous (determinant R)) (s₀ : Interchange R)

theorem support (v : L.X) :
    v ∈ (components B hc s₀).primary ↔
      ∀ a, determinant R a = -1 → B.compact v a = 0 := by
  constructor
  · rintro ⟨w,rfl⟩ a ha
    change B.compact (projection B hc w) a = 0
    rw [projected,mask,ha]
    ring
  intro h
  refine ⟨v,?_⟩
  apply B.inj
  ext1 a
  change B.compact (projection B hc v) a = _
  rw [projected,mask]
  rcases sq_eq_one_iff.mp (determinant_square R a) with he|he
  · rw [he]
    ring
  rw [h a he,mul_zero]

theorem opposite (v : L.X) (a : R.native.K) :
    B.compact ((components B hc s₀).swap v) a = B.compact v (a * s₀.k) :=
  SiegelBarrier.shift _ _ _ _

/-- A pointwise multiplier is odd exactly as dictated by its
scalar function under the grading involution. -/
theorem odd {m : Module.End ℂ L.X} {f : R.native.K → ℂ}
    (hm : ∀ v a, B.compact (m v) a = f a * B.compact v a)
    (hf : ∀ a, f (a * s₀.k) = -f a) (v : L.X) :
    m ((components B hc s₀).swap v) = -(components B hc s₀).swap (m v) := by
  apply B.inj
  ext1 a
  rw [hm,opposite,map_neg,neg_apply,opposite,hm,hf,neg_mul,neg_neg]

end BMSZ.Theory.SiegelComponent
