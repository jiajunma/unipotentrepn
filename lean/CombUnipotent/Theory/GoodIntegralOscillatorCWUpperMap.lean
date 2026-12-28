import CombUnipotent.Theory.GoodIntegralOscillatorCWUpperSeparate

/-! # Injective maps into admissible modules preserve strict filtrations after closure -/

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


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual
open SiegelFrobenius Family.SiegelFactors
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open SiegelSeed Diagonal.Forms
namespace Exact
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

variable {X Y : Type}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    {t : R.G →* (X →L[ℂ] X)} {u : R.G →* (Y →L[ℂ] Y)}
    {M : Submodule ℂ X}
    (a : ModuleOf R t) (b : ModuleOf R u) (r : Rank R u)
    (p : X →L[ℂ] Y)
    (ep : ∀ g x, p (t g x) = u g (p x))


include a b r ep

theorem injective_chain [ContinuousConstSMul ℂ Y] [T2Space Y] {n : ℕ}
    (hi : Function.Injective p) (h : Chain t ⊥ M n) :
    Chain u ⊥ (M.map p.toLinearMap).topologicalClosure n := by
  induction h with
  | start h =>
    have h₁ := Sharp.closure_sub (u := u) p ep h
    have hY : (Submodule.map p.toLinearMap ⊥).topologicalClosure = ⊥ := by
      rw [Submodule.map_bot]
      exact bot_unique (Submodule.topologicalClosure_minimal _ le_rfl isClosed_singleton)
    rw [hY] at h₁ ⊢
    exact .start h₁
  | @step M N n h hlt hN ih =>
    have hm : Subrepresentation t M := by cases h <;> assumption
    have hk (x : X) (hx : p x = 0) : ∃ z, (0 : X →L[ℂ] X) z = x :=
      ⟨0,hi (by change p 0 = p x; rw [map_zero,hx])⟩
    have he := Sharp.strict_closure a b r p (0 : X →L[ℂ] X) ep hk hm hN hlt
    have hs : M.comap (0 : X →L[ℂ] X).toLinearMap = N.comap
        (0 : X →L[ℂ] X).toLinearMap := by simp
    exact ih.step (lt_of_le_of_ne (Submodule.topologicalClosure_mono
      (Submodule.map_mono hlt.le)) (he.resolve_right (not_not.mpr hs)))
      (Sharp.closure_sub (u := u) p ep hN)

end Exact
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
