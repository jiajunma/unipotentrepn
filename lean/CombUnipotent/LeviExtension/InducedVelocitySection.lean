import Mathlib.Topology.CompactOpen
import CombUnipotent.LeviExtension.CompactModelOverlap
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedSectionJet
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedVelocityHalf
import CombUnipotent.LeviExtension.InducedBasisInverted
import CombUnipotent.LeviExtension.InducedForwardFactor
import CombUnipotent.LeviExtension.InducedOrbitDerivative
import CombUnipotent.LeviExtension.InducedOrbitTrace
import CombUnipotent.LeviExtension.InducedFrameModulus
import CombUnipotent.LeviExtension.InducedEvaluationModel
import CombUnipotent.LeviExtension.InducedShearModel
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology Matrix Matrix.Norms.Elementwise
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {H J : Type} [Group H] [Group J]

/-- The compact orbit half trace formula for a velocity lifted to the given realized sections. -/
theorem levi_velocity_section [TopologicalSpace H] [IsTopologicalGroup H] (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x)) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (ρ : H →* (Matrix κ κ ℂ)) (hr : Continuous ρ) (L : Subgroup H) (P : Subgroup H) (hL : ∀ g, g ∈ L ↔ leviDiagonal l C s (ρ g)) (hP : ∀ g, g ∈ P ↔ leviParabolic l C s (ρ g)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) [DiscreteTopology {z : H // ρ z = 1}] (k : ℕ) (hk : 0 < k) (hcen : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ k = 1) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) (hloc : ∀ a : X × Z, ∃ f : X × Z → H, ContinuousAt f a ∧ ∀ᶠ x in 𝓝 a, ρ (f x) = radicalChart X Z x) [MeasurableSpace H] [BorelSpace H] [T2Space H] [SecondCountableTopology H] [LocallyCompactSpace P] (μ : Measure L) [SFinite μ] [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure X) [SFinite ν] [ν.IsAddHaarMeasure] (ξ : Measure Z) [SFinite ξ] [ξ.IsAddHaarMeasure] [LocallyCompactSpace H] (K : Subgroup H) [MeasurableSpace K] [BorelSpace K] [CompactSpace K] (hcl : IsClosed (P : Set H)) (cover : ∀ g : H, ∃ a : P, ∃ t : K, a.val * t.val = g) (dk : Measure K) [dk.IsHaarMeasure] [dk.IsMulRightInvariant] (dg : Measure H) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] (hK : ∀ q : K, ρ q.val * (ρ q.val)ᴴ = 1) : ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ (X × Z)) (N : Fin d → Matrix κ κ ℂ), (∀ i, N i = radicalTangent X Z (b i)) ∧ (∀ i j, realFrameEntry (N i) (N j) = if i = j then 1 else 0) ∧ ∃ D : Decomposition P dk, (∀ p : P, D.δ p = |(Matrix.of fun i j => realFrameEntry (N i) (ρ p.val * N j * ρ p.val⁻¹)).det|) ∧ ∀ (V : Action J) (W : Action H) (S : Sections D V W) (k₀ : K) (y : W.V) (g : ℝ → H) (p : ℝ → P) (c : ℝ → K) (hfactor : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (k₀ : H)⁻¹ * g t = (p t : H) * (c t : H) * (k₀ : H)⁻¹) (z : W.V) (hy : sectionJet (fun t => W.act (g t) y) y z) (d₀ : W.V) (w₁ : V.V) (h0 : p 0 = 1) (hd₀ : sectionJet (fun t => W.act ((c t : H) * (k₀ : H)⁻¹) y) (W.act (k₀ : H)⁻¹ y) d₀) (U : Matrix κ κ ℂ) (A : Matrix κ κ ℂ) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => ρ (p t).val a b) (U a b) 0) (hg : g 0 = 1) (hc₀ : c 0 = 1) (hA : ∀ i j : κ, HasDerivAt (fun t : ℝ => ρ (g t) i j) (A i j) 0) (hlevi : sectionJet (fun t => V.act (S.levi (p t)) (invertedValue S k₀ y)) (invertedValue S k₀ y) w₁) (hpc : ContinuousAt p 0), invertedValue S k₀ z = sectionAtOne S d₀ + (w₁ + (((Matrix.trace (A * (ρ (k₀ : H) * adjointTraceMatrix N * ρ (k₀ : H)⁻¹))).re : ℂ) / 2) • invertedValue S k₀ y) := by
  obtain ⟨d, b, N, hn, ho, D, hD, _⟩ :=
    levi_basis_inverted (J := J) l hl C s hc hs hgC hgs hC hS X Z hX hZ ρ hr L P hL hP hp k hk
      hcen he w hw hloc μ ν ξ K hcl cover dk dg
  refine ⟨d, b, N, hn, ho, D, hD, ?_⟩
  intro V W S k₀ y g p c hfactor z hy d₀ w₁ h0 hd₀ U A hF hg hc₀ hA hlevi hpc
  let B := ρ (k₀ : H)⁻¹ * A * ρ (k₀ : H)
  obtain ⟨hJ, hb⟩ :=
    levi_forward_factor ρ P K hK k₀ g p c hfactor h0 U B hF hg hc₀
      (levi_orbit_derivative ρ (k₀ : H) g A hA)
  have hF0 : (fun t : ℝ => ρ (p t).val) 0 = 1 := by
    simp only [h0, Subgroup.coe_one, inv_one, map_one]
  have hJ0 : (fun t : ℝ => ρ (p t).val⁻¹) 0 = 1 := by
    simp only [h0, Subgroup.coe_one, inv_one, map_one]
  have hδ := section_jet_adjoint_frame D p (fun t => ρ (p t).val)
    (fun t => ρ (p t).val⁻¹) U B N ho hF0 hJ0 hF hJ hb
    (Filter.Eventually.of_forall fun t => hD (p t))
  dsimp only [B] at hδ
  rw [levi_orbit_trace (ρ (k₀ : H)⁻¹) A (ρ (k₀ : H))
    (adjointTraceMatrix N)] at hδ
  exact levi_velocity_half S k₀ y g p c hfactor z hy d₀ h0 hpc hd₀ _ hδ w₁ hlevi

end BMSZ.Theory.LeviExtension
