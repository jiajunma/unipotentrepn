import CombUnipotent.Theory.JAMSMassBlocks
import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-! # Moderate growth of the initial diagonal -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Minimal BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open BMSZ.Theory.Paper.JAMS.Highest

theorem mass_continuous_majorant {G : Type} [MeasurableSpace G] (μ : Measure G) (w : G → ℝ) {V :
    Type} [TopologicalSpace V] (H : G → ℝ) (k : ℕ) (q : V → ℝ) (hq : Continuous q) :
    Continuous (fun x ↦ (∫ g, w g ^ 2 * H g ^ (2*k) ∂μ) * (q x)^2) := by
  exact continuous_const.mul (hq.pow 2)

theorem mass_form_root {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {B :
    Positive.Form V} (hb : ∀ x, Positive.Nonnegative (B x x)) (hc : Continuous fun z : V × V ↦ B
    z.1 z.2) (p : Seminorm ℂ V) (h : ∀ x, p x = Real.sqrt (B x x).re) :
    Continuous p ∧ ∀ x, p x ^ 2 = (B x x).re := by
  constructor
  · have ht : Continuous (fun x ↦ Real.sqrt (B x x).re) :=
      Real.continuous_sqrt.comp
        (Complex.continuous_re.comp (hc.comp (continuous_id.prodMk continuous_id)))
    exact ht.congr (fun x ↦ (h x).symm)
  · intro x
    rw [h, Real.sq_sqrt (hb x).1]

theorem mass_form_seminorm {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V} (hb : ∀
    x, Positive.Nonnegative (B x x)) :
    ∃ p : Seminorm ℂ V, ∀ x, p x = Real.sqrt (B x x).re := by
  letI : PreInnerProductSpace.Core ℂ V := Positive.preInner hb
  letI : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : NormedSpace ℂ V := InnerProductSpace.Core.toNormedSpace
  exact ⟨normSeminorm ℂ V, fun _ ↦ rfl⟩

theorem mass_growth_on_action {G : Type} [Group G] [TopologicalSpace G] {X : Action G} {n : ℕ} {m :
    G → Mat n} {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (hc : TypeACW m X d) :
    Symplectic.RadialGrowth.Uniform (BMSZ.Theory.Paper.JAMS.height m) (operators X) := by
  exact hc.2.2.2.2.2.1

theorem mass_growth_square {G : Type} {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] (H : G → ℝ) (A : G → V →L[ℂ] V) (hg :
    Symplectic.RadialGrowth.Uniform H A) {B : Positive.Form V} (p : Seminorm ℂ V) (hp : Continuous
    p) (he : ∀ x, p x ^ 2 = (B x x).re) :
    ∃ (k : ℕ) (q : Seminorm ℂ V), Continuous q ∧ ∀ g x, (B (A g x) (A g x)).re ≤ H g ^ (2*k) *
      (q x)^2 := by
  obtain ⟨k, q, hq, h⟩ := hg p hp
  refine ⟨k, q, hq, ?_⟩
  intro g x
  rw [← he, Nat.mul_comm 2 k, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (apply_nonneg p _) (h g x) 2

theorem mass_polynomial_of_majorant {G : Type} [MeasurableSpace G] (μ : Measure G) (w : G → ℝ) {V :
    Type} [AddCommGroup V] [Module ℂ V] (B : ℕ → Positive.Form V) (u : G → V) (d : ℕ) {M : ℝ} (h0 :
    massTotal μ w (B 0) u ≤ M) (h : ∀ k : ℕ, MassFinite μ w (B k) u ∧ massTotal μ w (B k) u ≤
    ((k:ℝ)+1)^d * massTotal μ w (B 0) u) :
    ∀ k : ℕ, MassFinite μ w (B k) u ∧ massTotal μ w (B k) u ≤ ((k:ℝ)+1)^d * M := by
  intro k
  exact ⟨(h k).1, (h k).2.trans (mul_le_mul_of_nonneg_left h0 (by positivity))⟩

theorem mass_growth_integral {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {w : G → ℝ} (hw : Continuous w) {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ
    V] {B : Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) (hb : ∀ x,
    Positive.Nonnegative (B x x)) {u : G → V} (hu : Continuous u) (H : G → ℝ) (k : ℕ) (c : ℝ) (hi :
    Integrable (fun g ↦ w g ^ 2 * H g ^ (2*k)) μ) (hm : ∀ g, massDiagonal B u g ≤ H g ^ (2*k) *
    c^2) :
    MassFinite μ w B u ∧ massTotal μ w B u ≤ (∫ g, w g ^ 2 * H g ^ (2*k) ∂μ) * c^2 := by
  have hle (g : G) : w g ^ 2 * massDiagonal B u g ≤ w g ^ 2 * H g ^ (2*k) * c^2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm g) (sq_nonneg _)
  have hh := mass_weighted_dominance μ hw hc hb hu (hi.mul_const (c^2)) hle
  rw [integral_mul_const] at hh
  exact hh

end BMSZ.Theory.Paper.JAMS
