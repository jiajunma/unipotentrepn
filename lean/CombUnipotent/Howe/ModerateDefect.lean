import CombUnipotent.Howe.ModerateLimits

/-!
# Estimates when an infinitesimal operator is skew up to a bounded form

Taking real parts suffices. The error in moving a single derivative
is of order zero. Moving just one derivative also suffices for
testing a sum of squares against a bounded family.
-/

noncomputable section
namespace BMSZ.Howe.Moderate
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Sobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate

variable {E : Type} [AddCommGroup E] [Module ℂ E] {p : Seminorm ℂ E}
  {J : Form E} (hJ : ∀ x, J x x = ↑((p x)^2))

def Defect (p : Seminorm ℂ E) (J : Form E) (D : Module.End ℂ E) (C : ℝ) : Prop :=
  ∀ u v, |(J (D u) v).re + (J u (D v)).re| ≤ C * p u * p v

def Skew (J : Form E) (D : Module.End ℂ E) : Prop :=
  ∀ u v, (J (D u) v).re = -(J u (D v)).re

variable {D : Module.End ℂ E} {C : ℝ}

theorem Skew.defect (h : Skew J D) : Defect p J D 0 := by
  intro u v
  rw [h,neg_add_cancel,abs_zero,zero_mul,zero_mul]

include hJ in
theorem Skew.energy (h : Skew J D) (x : E) :
    (J x (D (D x))).re = -(p (D x))^2 := by
  have e := h x (D x)
  rw [hJ,Complex.ofReal_re] at e
  linarith

include hJ in
theorem Defect.energy (h : Defect p J D C) (x : E) :
    p (D x)^2 ≤ C^2 * (p x)^2 - 2 * (J x (D (D x))).re := by
  have e := (le_abs_self _).trans (h x (D x))
  rw [hJ,Complex.ofReal_re] at e
  nlinarith [sq_nonneg (C * p x - p (D x))]

variable {Z : Type} {l : Filter Z} {x y : Z → E}

include hJ in
theorem Defect.test (h : Defect p J D C) (hc : 0 ≤ C)
    (hx : SmallAt p l (fun z ↦ D (x z))) (hy : Limited p l y)
    (hd : Limited p l (fun z ↦ D (y z))) :
    Tendsto (fun z ↦ (J (D (D (x z))) (y z)).re) l (𝓝 0) := by
  have he := hx.mul_limited hy (a := fun z ↦
    (J (D (D (x z))) (y z)).re + (J (D (x z)) (D (y z))).re)
    hc (fun z ↦ h _ _)
  simpa only [add_sub_cancel_right,sub_zero] using he.sub (small_pair hJ hx hd)

end BMSZ.Howe.Moderate
