import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import CombUnipotent.Theory.InducedUnitaryHaar
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedShearPower
import CombUnipotent.LeviExtension.InducedShearSection
import CombUnipotent.LeviExtension.InducedShearModel
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology

variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {κ ι H : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Group H]

open scoped Matrix.Norms.Elementwise

open SmoothInduction
variable {J : Type} [Group J]

/-- A single decomposition from the full power chart gives the inverted section derivative for every pair of actions. -/
theorem levi_frame_inverted [TopologicalSpace H] [IsTopologicalGroup H] (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x)) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (ρ : H →* (Matrix κ κ ℂ)) (hr : Continuous ρ) (L : Subgroup H) (P : Subgroup H) (hL : ∀ g, g ∈ L ↔ leviDiagonal l C s (ρ g)) (hP : ∀ g, g ∈ P ↔ leviParabolic l C s (ρ g)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) [DiscreteTopology {z : H // ρ z = 1}] (k : ℕ) (hk : 0 < k) (hcen : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ k = 1) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) (hloc : ∀ a : X × Z, ∃ f : X × Z → H, ContinuousAt f a ∧ ∀ᶠ x in 𝓝 a, ρ (f x) = radicalChart X Z x) [MeasurableSpace H] [BorelSpace H] [T2Space H] [SecondCountableTopology H] [LocallyCompactSpace P] (μ : Measure L) [SFinite μ] [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure X) [SFinite ν] [ν.IsAddHaarMeasure] (ξ : Measure Z) [SFinite ξ] [ξ.IsAddHaarMeasure] [LocallyCompactSpace H] (K : Subgroup H) [MeasurableSpace K] [BorelSpace K] [CompactSpace K] (hcl : IsClosed (P : Set H)) (cover : ∀ g : H, ∃ a : P, ∃ t : K, a.val * t.val = g) (dk : Measure K) [dk.IsHaarMeasure] [dk.IsMulRightInvariant] (dg : Measure H) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] (b : Module.Basis ι ℝ (X × Z)) (N : ι → Matrix κ κ ℂ) (hn : ∀ i, N i = radicalTangent X Z (b i)) (ho : ∀ i j, realFrameEntry (N i) (N j) = if i = j then 1 else 0) : ∃ D : Decomposition P dk, (∀ p : P, D.δ p = |(Matrix.of fun i j => realFrameEntry (N i) (ρ p.val * N j * ρ p.val⁻¹)).det|) ∧ ∀ (V : Action J) (W : Action H) (S : Sections D V W) (k₀ : K) (y : W.V) (g : ℝ → H) (p : ℝ → P) (c : ℝ → K) (hfactor : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (k₀ : H)⁻¹ * g t = (p t : H) * (c t : H) * (k₀ : H)⁻¹) (z : W.V) (hy : sectionJet (fun t => W.act (g t) y) y z) (u w₁ : V.V) (m : LeviLaw S) (h0 : p 0 = 1) (hu : sectionJet (fun t => invertedValue S (k₀ * (c t)⁻¹) y) (invertedValue S k₀ y) u) (U : Matrix κ κ ℂ) (B : Matrix κ κ ℂ) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => ρ (p t).val a b) (U a b) 0) (hJ : ∀ a b : κ, HasDerivAt (fun t : ℝ => ρ (p t).val⁻¹ a b) ((-U) a b) 0) (hb : (B - U)ᴴ = -(B - U)) (hlevi : sectionJet (fun t => V.act (S.levi (p t)) (invertedValue S k₀ y)) (invertedValue S k₀ y) w₁) (hcont : ContinuousAt (fun z : ℝ × V.V => normalizedOperator S (p z.1) z.2) (0, u)), invertedValue S k₀ z = u + (w₁ + (((Matrix.trace (B * adjointTraceMatrix N)).re : ℂ) / 2) • invertedValue S k₀ y) := by
  obtain ⟨D, hD⟩ := levi_frame_power l hl C s hc hs hgC hgs hC hS X Z hX hZ ρ hr L P hL hP hp k hk hcen he w hw hloc μ ν ξ K hcl cover dk dg b N hn ho
  refine ⟨D, hD, ?_⟩
  intro V W S k₀ y g p c hfactor z hy u w₁ m h0 hu U B hF hJ hb hlevi hcont
  exact levi_frame_section (J := J) ρ P K dk D N ho hD V W S k₀ y g p c hfactor z hy u w₁ m h0 hu U B hF hJ hb hlevi hcont

end BMSZ.Theory.LeviExtension
