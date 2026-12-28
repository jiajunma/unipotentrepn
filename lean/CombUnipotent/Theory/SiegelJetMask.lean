import CombUnipotent.Theory.SiegelJetRight

/-! # The component projector has zero derivative on a graph tangent -/

noncomputable section

namespace BMSZ.Theory.SiegelJet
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
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ}


variable {χ : R.native.K →* ℂ} {V : Submodule ℂ L.X}
    {f g : End ℂ L.X} {C : Components L χ}

variable {S : ScalarSection u ψ L} {m n : ℕ} {Q : Form (Fin m) b}
  {A₀ : Operators C b}

open scoped Matrix.Norms.Operator
open SiegelHighest
variable {P : Mat m → ℂ} {Z X Y : Mat m}
  {G : Chart S Q n} {v : L.X}

theorem stationary (f : ℝ → ℂ) (hd : DifferentiableAt ℝ f 0) (hs : ∀ t, f t ^ 2 = 1) :
    HasDerivAt f 0 0 := by
  have h : (fun t ↦ f t * f t) = fun _ ↦ (1:ℂ) := funext fun t ↦ by rw [← sq,hs]
  have ht := hd.hasDerivAt.fun_mul hd.hasDerivAt
  rw [h] at ht
  have hr := ht.unique (hasDerivAt_const 0 (1:ℂ))
  have hn : f 0 ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← sq,hs])
  have he : deriv f 0 = 0 := by
    apply mul_left_cancel₀ hn
    apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    rw [mul_zero,mul_zero]
    linear_combination hr
  simpa only [he] using hd.hasDerivAt

structure Component (G : Chart S Q n) (χ : R.native.K →* ℂ) : Prop where
  square : ∀ k, χ k ^ 2 = 1
  scalar : χ = 1 ∨ ∀ k, χ k = (G.Z k).det

theorem Component.derivative (c : Component G χ) {p : ℝ → R.native.K}
    (h : Tangent (fun t ↦ G.Z (p t)) X) :
    HasDerivAt (fun t ↦ SiegelComponent.mask χ (p t)) 0 0 := by
  have hd : DifferentiableAt ℝ (fun t ↦ χ (p t)) 0 := by
    rcases c.scalar with rfl|he
    · exact differentiableAt_const _
    simp_rw [he]
    exact SiegelGraph.differentiable_det fun i j ↦ (h i j).differentiableAt
  have hh := ((stationary _ hd (fun _ ↦ c.square _)).const_add 1).div_const 2
  simpa only [SiegelComponent.mask,zero_div] using hh

end BMSZ.Theory.SiegelJet
