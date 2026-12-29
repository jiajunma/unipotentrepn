import CombUnipotent.Analysis.NativeRallisReductiveSpectrum
import CombUnipotent.Analysis.NativeRallisReductiveMinimum
import CombUnipotent.Howe.TraceScaled

/-! # Small coadjoint translates of every limiting frequency -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep QuotientDual
open Symplectic.RadialGrowth Compact MeasureTheory Filter Topology
open BMSZ.Analysis.Heisenberg.Fourier FourierTransform
open scoped Classical SchwartzMap

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)}
  [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace K]
  {D : Fin n → E →L[ℂ] E} [FiniteDimensional ℝ R]
  (a : CW d π) (hs : ∀ x, Continuous fun g ↦ π g x)
  (q : BMSZ.Howe.Scale.Controlled π) (hd : ∀ i, Generates π (M.chart.d i) (D i))
  {κ : Type*} {l : Filter κ} [l.NeBot] {r : κ → ℝ}
  {v : κ → E} {L : κ → E →L[ℂ] ℂ} {Λ : 𝓢(Box n, ℂ) → ℂ}
  (hr : Tendsto r l (𝓝 0)) (hn : ∀ᶠ i in l, r i ≠ 0)
  (hv : ∀ i, q.p (v i) = 1) (hL : ∀ i x, ‖L i x‖ ≤ q.p x)
  (hu : ∀ φ, Tendsto (fun i ↦
    L i ((Window.unit M.chart).smear hs (r i) φ (v i))) l (𝓝 (Λ φ)))

theorem symbol_reflect (c : Frame V n) (ξ : Box n) (m : ℕ) :
    c.symbol ξ (-phase) m = c.symbol (-ξ) phase m := by
  simp only [Frame.symbol,Pi.neg_apply,Complex.ofReal_neg,mul_neg,neg_mul]

include a hd hr hn hv hL hu

theorem scaled_trace_symbol {ξ : Box n}
    (hx : ∀ U ∈ 𝓝 ξ, ∃ ψ : 𝓢(Box n, ℂ), tsupport ψ ⊆ U ∧
      Λ (raw _ ψ) ≠ 0) {m : ℕ} (hm : 0 < m) :
    c.symbol ξ (-phase) m = 0 := by
  have hh := reflected_spectrum (limitFunctional hs hu) hx
  have hr' : Tendsto (fun i ↦ (r i : ℂ)) l (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto _).comp hr
  rw [symbol_reflect]
  exact spectrum_symbol a hd
    (fun i φ ↦ testOperator (L i) ((Window.unit M.chart).smear hs (r i) φ (v i)))
    (limitFunctional hs hu) signedJets hr' raw_jets
    (scaled_tests hs q hd hr hn hv hL hu) hh hm

theorem scaled_trace_vanish {ξ : Box n} {m : ℕ} (hm : 0 < m)
    (hx : c.symbol ξ (-phase) m ≠ 0) :
    ∃ U ∈ 𝓝 ξ, ∀ ψ : 𝓢(Box n, ℂ), tsupport ψ ⊆ U → Λ (raw _ ψ) = 0 := by
  by_contra! he
  exact hx (scaled_trace_symbol a hs q hd hr hn hv hL hu he hm)

theorem scaled_trace_contract {ξ : Box n}
    (hx : ∀ U ∈ 𝓝 ξ, ∃ ψ : 𝓢(Box n, ℂ), tsupport ψ ⊆ U ∧ Λ (raw _ ψ) ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : G, ∀ i : Fin n,
      ‖∑ j, ξ j * M.chart.adjoint g (axis i) j‖ < ε := by
  exact contract_small M (neg_ne_zero.mpr phase_ne)
    (fun _ hm _ ↦ scaled_trace_symbol a hs q hd hr hn hv hL hu hx hm) he

end BMSZ.Analysis.OpenCell.Reductive
