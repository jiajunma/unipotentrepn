import CombUnipotent.Theory.SiegelScopeNatural
import CombUnipotent.Analysis.OpenCellRallisEquiv

/-! # A full compact realization carries precisely the smooth induction topology -/

noncomputable section

namespace BMSZ.Theory.SiegelScope
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact.IntegralTests
open SiegelSeed Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open SiegelResidual

open SiegelLength
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs}
  (u : F.Coordinates i) (hn : 0 < R.sig.dim)
  {ψ ν : u.frame.native.large →* ℂ} {L L' : Sections R}

include hn in
/-- The auxiliary function in the compact realization is forced. -/
theorem covariance (B : (plane u.frame.native).Series ψ ν L) :
    ν = u.frame.native.char ψ :=
  MonoidHom.ext fun t ↦ (B.normalized t).trans (SiegelLength.normalized _ hn ψ t).symm

def scalar (B : (plane u.frame.native).Series ψ ν L) : ScalarSection u ψ L := by
  obtain rfl := covariance u hn B
  exact ⟨B.compact,B.injective,B.full,B.formula⟩

def series (B : ScalarSection u ψ L) :
    (plane u.frame.native).Series ψ (u.frame.native.char ψ) L :=
  ⟨SiegelLength.normalized _ hn ψ,B.compact,B.inj,B.full,B.formula⟩

include hn
theorem identify (B : (plane u.frame.native).Series ψ ν L) (T : ScalarSection u ψ L') :
    ∃ e : L.X ≃L[ℂ] L'.X,
      ∀ g x, e (L.τ g x) = L'.τ g (e x) := by
  obtain ⟨e,_,he⟩ := (scalar u hn B).identify T
  exact ⟨e,he⟩

theorem same_length (B : (plane u.frame.native).Series ψ ν L) (T : ScalarSection u ψ L')
    (r : ℕ) : AtMost L.τ r ↔ AtMost L'.τ r := by
  obtain ⟨e,he⟩ := identify u hn B T
  constructor
  · exact single (i := e.toContinuousLinearMap) he e.bijective
  refine single (i := e.symm.toContinuousLinearMap) ?_ e.symm.bijective
  intro g x
  apply e.injective
  change e (e.symm _) = e (L.τ g (e.symm x))
  rw [he,e.apply_symm_apply,e.apply_symm_apply]

end BMSZ.Theory.SiegelScope
