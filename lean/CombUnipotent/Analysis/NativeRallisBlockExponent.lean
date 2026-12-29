import CombUnipotent.Analysis.NativeRallisBlockRestriction
import CombUnipotent.Analysis.NativeRallisBlockOverlap
import CombUnipotent.Analysis.NativeRallisBlockBound

/-! # General inducing characters and the quadratic diagonal twist -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional.OnBlocks
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.BlockRow Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind}
  {Z : BlockRow AG UG RG s}
  {u : Z.Coordinates} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections RG}

/-- The inducing character of (7.12)--(7.13) with its real exponent.
The deck involution acts by the nontrivial scalar in the metaplectic case. -/
structure SiegelCharacter (u : Z.Coordinates) (ψ : u.frame.native.large →* ℂ)
    (ν : ℝ) : Prop where
  continuous : Continuous ψ
  exponent : u.frame.native.forms.HasExponent u.frame.native.space
    (u.frame.native.splitCoordinates.middle u.frame.native.space u.frame.native.form)
    u.frame.native.diagonal u.frame.native.paper ψ ν
  genuine : s = .B → ∀ t : u.frame.native.large,
    RG.native.defining.data.rep t.val = 1 → t ≠ 1 → ψ t = -1

namespace SiegelCharacter
variable {ν : ℝ} (c : SiegelCharacter u ψ ν)

/-- Equation (7.13), before any specialization to a Rallis character. -/
def restriction (u : Z.Coordinates) (ψ : u.frame.native.large →* ℂ) : AG.G →* ℂ :=
  ψ.comp (diagonalLift u.frame.native.diagonal)

theorem quadratic (u : Z.Coordinates) (ψ : u.frame.native.large →* ℂ) (g : AG.G) :
    restriction u ψ g ^ 2 = 1 := by
  let p := u.frame.native
  let a := p.splitCoordinates
  exact p.forms.quadratic_type p.space (a.isometry p.space p.form) (a.middle p.space p.form)
    p.form p.diagonal a.image p.size p.paper ψ u.C₃.cont
    (Z.d.defining u.C₀ u.C₃ (Z.phase)) (χ := restriction u ψ) (fun _ ↦ rfl) g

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

open SiegelSeed

theorem on_plane (u : Z.Coordinates) :
    NativePlane.maximal RG ∧
      ∀ g : RG.G, g ∈ u.frame.native.large ↔
        Keeps u.frame.native.nativeFrame.X (rep RG g) :=
  ⟨u.frame.native.full_rank,u.frame.native.parabolic⟩

/-- The absolute character in (6.5) on the complex subspace itself. -/
def hasPower (u : Z.Coordinates) (ψ : u.frame.native.large →* ℂ) (ν : ℝ) : Prop :=
  ∀ t : u.frame.native.large,
    ‖ψ t‖ = ‖(u.frame.native.nativeFrame.block (u.frame.native.keeps t)).det‖ ^ ν

theorem exponent_iff :
    u.frame.native.forms.HasExponent u.frame.native.space
        (u.frame.native.splitCoordinates.middle u.frame.native.space u.frame.native.form)
        u.frame.native.diagonal u.frame.native.paper ψ ν ↔ hasPower u ψ ν := by
  unfold Diagonal.Forms.HasExponent hasPower
  apply forall_congr'
  intro t
  rw [u.frame.native.complex_block,u.frame.native.siegel_block]
  rfl

theorem metaplectic (u : Z.Coordinates) : RG.sig.kind = .M ↔ s = .B := by
  have e : AG.sig.kind = s.dual := by rw [Z.d.src,Z.kind]
  rcases Z.d.signature.kinds with ⟨hr,ha,_⟩|⟨hr,_⟩
  · unfold ActualExtension.orth at hr ha
    rw [e] at ha
    cases h : s <;> simp [Kind.dual,h] at ha ⊢ <;> rcases hr with hr|hr <;> simp [hr]
  · rw [hr,e]
    cases s <;> simp [Kind.dual]

theorem of_plane (hψ : Continuous ψ) (hν : hasPower u ψ ν)
    (hz : RG.sig.kind = .M → ∀ t : u.frame.native.large,
      rep RG t.val = 1 → t ≠ 1 → ψ t = -1) : SiegelCharacter u ψ ν :=
  ⟨hψ,exponent_iff.mpr hν,fun h ↦ hz ((metaplectic u).mpr h)⟩

end SiegelCharacter
end BMSZ.Theory.GoodIntegral.Directional.OnBlocks
