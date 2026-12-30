import CombUnipotent.Howe.ScalarRanks
import CombUnipotent.Theory.SiegelGenerationRows

/-! # A paired basis at the actual integral exponent -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

open Module BMSZ.Analysis.Symplectic.Two
open scoped Matrix
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
set_option maxHeartbeats 3400000

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ψ ξ : u.frame.native.large →* ℂ} {L : Sections R}

/-- Split signature identifies the rank of the original plane. -/
theorem plane_rank (u : F.Coordinates k) : finrank ℂ u.frame.native.X = R.sig.p := by
  have h := u.frame.native.dim_X
  change 2 * finrank ℂ u.frame.native.X = R.sig.p + R.sig.q at h
  rw [← split F k] at h
  omega

/-- The real and quaternionic graph coordinates have the specified form signs. -/
theorem graph_signs (F : Family A U R s xs q) (k : Cases s xs)
    {b : Bool} (hs : if b then s = .Dstar else s = .C ∨ s = .M) :
    R.space.ε = SiegelGenerator.sign b ∧ R.space.d = 1 := by
  rw [R.native.matched.eps,R.native.matched.d,Polar.Lie.sign,Polar.Lie.diagonal,
    Polar.Lie.grading,kind F k]
  cases b
  · rcases (show s = .C ∨ s = .M from hs) with h|h <;> rw [h] <;> exact ⟨rfl,rfl⟩
  rw [show s = .Dstar from hs]
  exact ⟨rfl,rfl⟩

/-- Choose a Witt basis of this plane with its two fixed structures. -/
theorem graph_basis (u : F.Coordinates k) {b : Bool} {n : ℕ}
    (hs : if b then s = .Dstar else s = .C ∨ s = .M) (dim : R.sig.p = SiegelBasis.degree b n) :
    Nonempty (SiegelWitt.Basis u (SiegelBasis.standard b n)) := by
  obtain ⟨he,hd⟩ := graph_signs F k (b := b) hs
  exact SiegelBasis.plane u rfl he hd ((plane_rank u).trans dim)

/-- The ordinary graph uses the trivial character and its half-integral real power. -/
theorem ordinary_power (hs : s = .C ∨ s = .M) (hψ : u.frame.native.Natural ψ)
    (pos : 0 < R.sig.dim) (t : u.frame.native.large) :
    u.frame.native.char ψ t =
      ((‖SiegelCharacter.determinant u.frame.native t‖ ^ (((R.sig.p:ℝ)-1)/2) : ℝ) : ℂ) := by
  have trivial : ψ = 1 := by
    have ht {s : Kind} {R : ClassicalGroup} {D : SiegelLength.Plane R} {φ : D.P →* ℂ}
        (h : s = .C ∨ s = .M) (c : D.Character s φ) : φ = 1 := by
      rcases h with rfl|rfl <;> exact MonoidHom.ext c.power
    exact ht hs (SiegelLength.character _ hψ)
  have hreal : ψ t = (‖ψ t‖ : ℂ) := by rw [trivial]; simp
  have h : ¬ (s = .B ∨ s = .D) := by rcases hs with h|h <;> simp [h]
  rw [SiegelCharacter.scalar_is_real _ hreal,natural_weight hψ pos,exponent F k,ite_eq_right h,ite_eq_left hs]

/-- Normalization for odd-dimensional ordinary planes, allowing a single coordinate. -/
theorem ordinary_normalized (S : ScalarSection u ψ L) (hs : s = .C ∨ s = .M)
    (hψ : u.frame.native.Natural ψ) (pos : 0 < R.sig.dim)
    {n : ℕ} (dim : R.sig.p = 2*n+1) : SiegelGraph.Model.Normalized S n := by
  intro t
  rw [ordinary_power hs hψ pos,
    show (((R.sig.p:ℝ)-1)/2) = n by rw [dim]; push_cast; ring,Real.rpow_natCast]
  rfl

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
