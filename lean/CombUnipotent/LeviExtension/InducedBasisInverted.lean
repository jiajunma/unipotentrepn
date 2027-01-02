import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import CombUnipotent.Theory.InducedUnitaryHaar
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedBasisChoose
import CombUnipotent.LeviExtension.InducedShearInverted
import CombUnipotent.LeviExtension.InducedShearModel
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology RealInnerProductSpace
variable {κ : Type} [Fintype κ] [DecidableEq κ]
open scoped Matrix.Norms.Elementwise
open SmoothInduction
variable {H J : Type} [Group H] [Group J]

/-- The actual grades yield one frame and one decomposition for all factored section jets. -/
theorem levi_basis_inverted [TopologicalSpace H] [IsTopologicalGroup H] (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x)) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (ρ : H →* (Matrix κ κ ℂ)) (hr : Continuous ρ) (L : Subgroup H) (P : Subgroup H) (hL : ∀ g, g ∈ L ↔ leviDiagonal l C s (ρ g)) (hP : ∀ g, g ∈ P ↔ leviParabolic l C s (ρ g)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) [DiscreteTopology {z : H // ρ z = 1}] (k : ℕ) (hk : 0 < k) (hcen : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ k = 1) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) (hloc : ∀ a : X × Z, ∃ f : X × Z → H, ContinuousAt f a ∧ ∀ᶠ x in 𝓝 a, ρ (f x) = radicalChart X Z x) [MeasurableSpace H] [BorelSpace H] [T2Space H] [SecondCountableTopology H] [LocallyCompactSpace P] (μ : Measure L) [SFinite μ] [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure X) [SFinite ν] [ν.IsAddHaarMeasure] (ξ : Measure Z) [SFinite ξ] [ξ.IsAddHaarMeasure] [LocallyCompactSpace H] (K : Subgroup H) [MeasurableSpace K] [BorelSpace K] [CompactSpace K] (hcl : IsClosed (P : Set H)) (cover : ∀ g : H, ∃ a : P, ∃ t : K, a.val * t.val = g) (dk : Measure K) [dk.IsHaarMeasure] [dk.IsMulRightInvariant] (dg : Measure H) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] : ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ (X × Z)) (N : Fin d → Matrix κ κ ℂ), (∀ i, N i = radicalTangent X Z (b i)) ∧ (∀ i j, realFrameEntry (N i) (N j) = if i = j then 1 else 0) ∧ ∃ D : Decomposition P dk, (∀ p : P, D.δ p = |(Matrix.of fun i j => realFrameEntry (N i) (ρ p.val * N j * ρ p.val⁻¹)).det|) ∧ ∀ (V : Action J) (W : Action H) (S : Sections D V W) (k₀ : K) (y : W.V) (g : ℝ → H) (p : ℝ → P) (c : ℝ → K) (hfactor : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (k₀ : H)⁻¹ * g t = (p t : H) * (c t : H) * (k₀ : H)⁻¹) (z : W.V) (hy : sectionJet (fun t => W.act (g t) y) y z) (u w₁ : V.V) (m : LeviLaw S) (h0 : p 0 = 1) (hu : sectionJet (fun t => invertedValue S (k₀ * (c t)⁻¹) y) (invertedValue S k₀ y) u) (U : Matrix κ κ ℂ) (B : Matrix κ κ ℂ) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => ρ (p t).val a b) (U a b) 0) (hJ : ∀ a b : κ, HasDerivAt (fun t : ℝ => ρ (p t).val⁻¹ a b) ((-U) a b) 0) (hb : (B - U)ᴴ = -(B - U)) (hlevi : sectionJet (fun t => V.act (S.levi (p t)) (invertedValue S k₀ y)) (invertedValue S k₀ y) w₁) (hcont : ContinuousAt (fun z : ℝ × V.V => normalizedOperator S (p z.1) z.2) (0, u)), invertedValue S k₀ z = u + (w₁ + (((Matrix.trace (B * adjointTraceMatrix N)).re : ℂ) / 2) • invertedValue S k₀ y) := by
  obtain ⟨d, b, N, hn, ho⟩ := levi_basis_choose l X Z
    (fun x => ((hX x.val).mp x.property).1)
    (fun z => ((hZ z.val).mp z.property).1)
  refine ⟨d, b, N, hn, ho, ?_⟩
  exact levi_frame_inverted (J := J) l hl C s hc hs hgC hgs hC hS X Z hX hZ ρ hr L P hL hP hp k hk hcen he w hw hloc μ ν ξ K hcl cover dk dg b N hn ho

end BMSZ.Theory.LeviExtension
