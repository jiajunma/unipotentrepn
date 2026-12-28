import CombUnipotent.Theory.GoodIntegralOscillatorCWChainStrict

/-! # Splitting a filtration when projected subspaces need not be closed -/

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
namespace Sharp
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

variable {X Y Z : Type}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    {t : R.G →* (X →L[ℂ] X)} {u : R.G →* (Y →L[ℂ] Y)}
    {v : R.G → Z →L[ℂ] Z} {M N : Submodule ℂ X}
    (a : ModuleOf R t) (b : ModuleOf R u) (r : Rank R u)
    (p : X →L[ℂ] Y) (i : Z →L[ℂ] X)
    (ep : ∀ g x, p (t g x) = u g (p x))
    (ei : ∀ g z, i (v g z) = t g (i z))
    (hk : ∀ x, p x = 0 → ∃ z, i z = x) (hi : Function.Injective i)

include ep in
theorem closure_sub [ContinuousConstSMul ℂ Y] (h : Subrepresentation t M) :
    Subrepresentation u (M.map p.toLinearMap).topologicalClosure := by
  have hg (g) : Set.MapsTo (u g) (M.map p.toLinearMap : Set Y) (M.map p.toLinearMap) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,h.2 g _ hx,ep g x⟩
  exact ⟨Submodule.isClosed_topologicalClosure _,fun g _ hx ↦
    (hg g).closure (u g).continuous hx⟩

include a b r ep ei hk hi

theorem closure_split [ContinuousConstSMul ℂ Y] [T2Space Y] {n : ℕ}
    (h : Chain t ⊥ M n) :
    ∃ z w, Chain u ⊥ (M.map p.toLinearMap).topologicalClosure z ∧
      Chain v ⊥ (M.comap i.toLinearMap) w ∧ n ≤ z + w := by
  induction h with
  | start h =>
    have h₁ := closure_sub (u := u) p ep h
    have h₂ := SiegelLength.preimage ei h
    have hY : (Submodule.map p.toLinearMap ⊥).topologicalClosure = ⊥ := by
      rw [Submodule.map_bot]
      exact bot_unique (Submodule.topologicalClosure_minimal _ le_rfl isClosed_singleton)
    have hZ : (⊥ : Submodule ℂ X).comap i.toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr hi
    rw [hY] at h₁ ⊢
    rw [hZ] at h₂ ⊢
    exact ⟨0,0,.start h₁,.start h₂,le_rfl⟩
  | @step M N n h hlt hN ih =>
    obtain ⟨z,w,hz,hw,hle⟩ := ih
    obtain ⟨z',hz',ha,ha'⟩ := SiegelLength.extend hz (closure_sub (u := u) p ep hN)
      (Submodule.topologicalClosure_mono (Submodule.map_mono hlt.le))
    obtain ⟨w',hw',hb,hb'⟩ := SiegelLength.extend hw (SiegelLength.preimage ei hN)
      (Submodule.comap_mono hlt.le)
    refine ⟨z',w',hz',hw',?_⟩
    have hm : Subrepresentation t M := by cases h <;> assumption
    rcases strict_closure a b r p i ep hk hm hN hlt with hv|hv
    · have := ha' hv
      omega
    have := hb' hv
    omega

end Sharp
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
