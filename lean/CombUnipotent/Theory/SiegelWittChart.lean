import CombUnipotent.Theory.SiegelWittConjugate

/-! # Ranks and compact action data in the null basis -/

noncomputable section

namespace BMSZ.Theory.SiegelWitt
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} {S : ScalarSection u ψ L}
  {Q : Form ι b} {n : ℕ}

namespace Basis
variable (E : Basis u Q)

structure Actions (S : ScalarSection u ψ L) where
  D : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ L.X
  M : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ L.X
  scalar : ∀ T v a, S.compact (M T v) a = Q.coordinate (E.Z a) T * S.compact v a
  tangent : ∀ X, Q.sharp X = Xᴴ → Q.sharp X = -X →
    ∃ p : ℝ → R.native.K, p 0 = 1 ∧
      (∀ a i j, HasDerivAt (fun t ↦ E.Z (a * p t) i j) ((E.Z a * X) i j) 0) ∧
      ∀ a v, HasDerivAt (fun t ↦ S.compact v (a * p t)) (S.compact (D X v) a) 0

def chart (a : E.Actions S) (hr : Fintype.card ι = if b then 2*n else 2*n+1) :
    Chart S Q n where
  rank := hr
  orthonormal := E.orthonormal
  Z := E.Z
  compatible k := (E.real k).compatible
  unitary k := (E.real k).unitary
  D := a.D
  M := a.M
  scalar := a.scalar
  tangent := a.tangent

end Basis

variable (P : SiegelProblem)

def Row (P : SiegelProblem) (b : Bool) : Prop :=
  if b then P.s = .Dstar else P.s = .C ∨ P.s = .M

theorem rank {Q : Form ι b} (E : Basis P.factors.chart Q) (h : Row P b) :
    Fintype.card ι = if b then 2*(P.xs.sum/2) else 2*(P.xs.sum/2)+1 := by
  have h₁ : finrank ℂ P.factors.chart.frame.native.X = Fintype.card ι := by
    rw [← E.e.finrank_eq,finrank_pi]
  have h₂ := P.factors.chart.frame.native.dim_X
  have h₃ := SiegelCharacter.ambient P.setup (Submodule.zero_mem _) P.family P.factors.k
  cases b with
  | false =>
    have hs : P.s = .C ∨ P.s = .M := h
    have hp := (parameters P (hs.imp_right Or.inl)).2
    have he : (P.R.sig.dim : ℝ) = 2 * ((P.xs.sum : ℝ)+1) := by
      rw [h₃]
      rcases hs with e|e <;> rw [e] <;> rfl
    have hd : P.R.sig.dim = 2 * (P.xs.sum+1) := by exact_mod_cast he
    change Fintype.card ι = 2 * (P.xs.sum/2)+1
    omega
  | true =>
    have hs : P.s = .Dstar := h
    have hp := (parameters P (.inr (.inr hs))).2
    have he : (P.R.sig.dim : ℝ) = 2 * (P.xs.sum : ℝ) := by rw [h₃,hs]; rfl
    have hd : P.R.sig.dim = 2 * P.xs.sum := by exact_mod_cast he
    change Fintype.card ι = 2 * (P.xs.sum/2)
    omega

end BMSZ.Theory.SiegelWitt
