import CombUnipotent.Analysis.NativeRallisCoefficient
import CombUnipotent.Analysis.NativeRallisSource
import CombUnipotent.Theory.GoodIntegralFullIntegral

/-!
# The character in the general doubling theorem

The absolute value is prescribed by (6.5). The diagonal character in (7.13)
is quadratic on both covers. It can be nontrivial. The second relevant
restriction is to the Levi block of the residual flag.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {Z : Family AG UG RG s xs q} {k : Cases s xs}
  {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections RG}

/-- The inducing character of (7.12)--(7.13) with its real exponent.
The deck involution acts by the nontrivial scalar in the metaplectic case. -/
structure SiegelCharacter (u : Z.Coordinates k) (ψ : u.frame.native.large →* ℂ)
    (ν : ℝ) : Prop where
  continuous : Continuous ψ
  exponent : u.frame.native.forms.HasExponent u.frame.native.space
    (u.frame.native.splitCoordinates.middle u.frame.native.space u.frame.native.form)
    u.frame.native.diagonal u.frame.native.paper ψ ν
  genuine : s = .B → ∀ t : u.frame.native.large,
    RG.native.defining.data.rep t.val = 1 → t ≠ 1 → ψ t = -1

namespace SiegelCharacter
variable {ν : ℝ} (c : SiegelCharacter u ψ ν)

theorem of_natural (a : u.frame.native.Natural ψ) :
    SiegelCharacter u ψ (parameter s) :=
  ⟨a.continuous,a.power.exponent _ _ _ _ _ _,a.genuine⟩

/-- Equation (7.13), before any specialization to a Rallis character. -/
def restriction (u : Z.Coordinates k) (ψ : u.frame.native.large →* ℂ) : AG.G →* ℂ :=
  ψ.comp (diagonalLift u.frame.native.diagonal)

theorem quadratic (u : Z.Coordinates k) (ψ : u.frame.native.large →* ℂ) (g : AG.G) :
    restriction u ψ g ^ 2 = 1 := by
  let p := u.frame.native
  let a := p.splitCoordinates
  exact p.forms.quadratic_type p.space (a.isometry p.space p.form) (a.middle p.space p.form)
    p.form p.diagonal a.image p.size p.paper ψ u.C₃.cont
    ((Z.d k).defining u.C₀ u.C₃ (Z.phase k)) (χ := restriction u ψ) (fun _ ↦ rfl) g

include c in
theorem diagonal_cont : Continuous (restriction u ψ) := by
  let p := u.frame.native
  let a := p.splitCoordinates
  obtain ⟨ha,hm,_⟩ := a.continuous p.space (a.middle p.space p.form)
    p.diagonal p.form (a.stabilizers p.hflag)
  exact c.continuous.comp (Diagonal.Forms.diagonal_continuous p.diagonal ha Z.cont hm)

def diagonal : Symplectic.UnitaryCharacter AG.G where
  val := restriction u ψ
  cont := c.diagonal_cont
  unit g := by
    have h := congrArg norm (quadratic u ψ g)
    rw [norm_pow,norm_one] at h
    nlinarith [norm_nonneg (restriction u ψ g)]

include c in
theorem bounds :
    ScalarBound u (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) ∧
      ScalarBound u (targetScalar fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹) := by
  let p := u.frame.native
  have hj := p.splitCoordinates.middle p.space p.form
  refine ⟨induced_bound u c.continuous c.exponent,?_⟩
  have hc := induced_bound u (ψ := reciprocal ψ)
    (c.continuous.comp continuous_inv) (c.exponent.reciprocal p.forms p.space hj p.diagonal)
  have hq : ⇑((reciprocal ψ).comp (smallLift p.diagonal)) =
      (fun x ↦ ((ψ.comp (smallLift p.diagonal)) x)⁻¹) :=
    funext fun _ ↦ reciprocal_apply _ _
  rwa [hq] at hc

include c in
theorem derivatives (S : ScalarSection u ψ L) (T : ScalarSection u (reciprocal ψ) L') :
    WeakOn L.τ {d | Direction d} ∧ WeakOn L'.τ {d | Direction d} := by
  obtain ⟨m⟩ := native_multiplication u
  exact ⟨(induced_first S m c.continuous).weak,
    (induced_first T m (c.continuous.comp continuous_inv)).weak⟩

end SiegelCharacter

end BMSZ.Theory.GoodIntegral.Directional
