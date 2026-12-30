import CombUnipotent.Howe.ScalarEvenCyclic
import CombUnipotent.Howe.ScalarGraphChains

/-! # The scalar generator on every inducing plane -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

open BMSZ.Theory.GoodIntegral BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open scoped Matrix ComplexConjugate

set_option maxHeartbeats 2600000

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {L : Sections R}

  {ψ ξ : u.frame.native.large →* ℂ}

/-- With even common grade on an ordinary orthogonal target the dimension
fixes an odd doubled coefficient. No further partition data enter. -/
theorem Scalar.even_bound (S : ScalarSection u ξ L) (hs : s = .C ∨ s = .M)
    (n : u.frame.native.Natural ψ) (c : ξ = ψ ∨ ξ = reciprocal ψ)
    (pos : 0 < R.sig.dim) {d : ℕ} (dim : R.sig.p = 2*d) :
    SiegelResidual.AtMost L.τ 1 := by
  have h1 : ψ = 1 := by
    have trivial {s : Kind} {R : ClassicalGroup} {D : SiegelLength.Plane R} {φ : D.P →* ℂ}
        (h : s = .C ∨ s = .M) (a : D.Character s φ) : φ = 1 := by
      rcases h with rfl|rfl <;> exact MonoidHom.ext a.power
    exact trivial hs (SiegelLength.character _ n)
  subst ψ
  have h2 : ξ = 1 := c.elim id fun h ↦ h
  subst ξ
  obtain ⟨E⟩ := Scalar.Orthogonal.basis u hs
  let r : ℝ := ((R.sig.p:ℝ)-1)/2
  have hn : ∀ p, u.frame.native.char 1 p =
      ((‖(SiegelLength.plane u.frame.native).det p‖ ^ r : ℝ) : ℂ) :=
    Scalar.ordinary_power hs n pos
  have hr : 2*(r:ℂ) = 2*(d:ℂ)-1 := by
    unfold r
    rw [dim]
    push_cast
    ring
  exact Scalar.Orthogonal.two_subspaces L.τ
    (fun _ h ↦ Scalar.Orthogonal.simple E S hn hr h)

/-- Both chain conditions for every scalar generator in the generated
ambient category, on its own plane with either inducing character. -/
theorem scalar_chains (b : ScalarSection u ξ L) (n : u.frame.native.Natural ψ)
    (c : ξ = ψ ∨ ξ = reciprocal ψ) :
    ACC L.τ ∧ WellFounded ((· < ·) : Invariant L.τ → _ → Prop) := by
  by_cases h : s = .C ∨ s = .M → R.sig.p ≠ 0 → Odd R.sig.p
  · exact Scalar.chains_except_even b n c h
  push Not at h
  obtain ⟨hs,hp,d,hd⟩ := h
  have pos : 0 < R.sig.dim := by
    change 0 < R.sig.p + R.sig.q
    omega
  have dim : R.sig.p = 2*d := by rw [two_mul]; exact hd
  exact SiegelResidual.chains_of_bound (Scalar.even_bound b hs n c pos dim)

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW
