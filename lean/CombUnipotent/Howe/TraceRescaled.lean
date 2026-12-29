import CombUnipotent.Howe.TraceScaled

/-!
# The central equations on actual rescaled coefficients

The sole convergence hypothesis concerns the undifferentiated
window. The Fourier convention here is to test M on the forward
Fourier transform of a function supported near the frequency.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Heisenberg.Fourier Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open Filter Topology
open scoped Classical SchwartzMap Matrix.Norms.Operator

variable {S : ClassicalGroup} {d : S.CoverData} {E : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]
  {π : S.G →* (E →L[ℂ] E)} {D : Fin (rank S) → E →L[ℂ] E}
  (a : CasselmanWallach d π) (hs : ∀ x, Continuous fun g ↦ π g x)
  (q : Controlled π) (hd : ∀ i, Generates π ((coordinates d).d i) (D i))
  {κ : Type*} {l : Filter κ} [l.NeBot] {r : κ → ℝ}
  {v : κ → E} {L : κ → E →L[ℂ] ℂ} {M : 𝓢(Box (rank S), ℂ) → ℂ}
  (hr : Tendsto r l (𝓝 0)) (hn : ∀ᶠ i in l, r i ≠ 0)
  (hv : ∀ i, q.p (v i) = 1) (hL : ∀ i x, ‖L i x‖ ≤ q.p x)
  (hu : ∀ φ, Tendsto (fun i ↦
    L i ((Window.unit (coordinates d)).smear hs (r i) φ (v i))) l (𝓝 (M φ)))

theorem symbol_reflect (ξ : Box (rank S)) (m : ℕ) :
    symbol S.sig (realBasis S) ξ (-phase) m = symbol S.sig (realBasis S) (-ξ) phase m := by
  simp only [symbol,Pi.neg_apply,Complex.ofReal_neg,mul_neg,neg_mul]

theorem coaction_adjoint (d : S.CoverData) (g : S.G) (ξ : Box (rank S)) (i : Fin (rank S)) :
    coaction (realBasis S) g⁻¹ ξ i = ∑ j, ξ j * (coordinates d).adjoint g (axis i) j :=
  chart_coaction g i ξ _ ((coordinates d).adjoint_spec g (axis i))

include a hd hr hn hv hL hu

theorem scaled_trace_symbol {ξ : Box (rank S)}
    (hx : ∀ U ∈ 𝓝 ξ, ∃ ψ : 𝓢(Box (rank S), ℂ), tsupport ψ ⊆ U ∧
      M (raw _ ψ) ≠ 0) {m : ℕ} (hm : 0 < m) :
    symbol S.sig (realBasis S) ξ (-phase) m = 0 := by
  have hh := reflected_spectrum (limitFunctional hs hu) hx
  have hr' : Tendsto (fun i ↦ (r i : ℂ)) l (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto _).comp hr
  rw [symbol_reflect]
  exact spectrum_symbol a hd
    (fun i φ ↦ testOperator (L i) ((Window.unit (coordinates d)).smear hs (r i) φ (v i)))
    (limitFunctional hs hu) signedJets hr' raw_jets
    (scaled_tests hs q hd hr hn hv hL hu) hh hm

theorem scaled_trace_vanish {ξ : Box (rank S)} {m : ℕ} (hm : 0 < m)
    (hx : symbol S.sig (realBasis S) ξ (-phase) m ≠ 0) :
    ∃ U ∈ 𝓝 ξ, ∀ ψ : 𝓢(Box (rank S), ℂ), tsupport ψ ⊆ U → M (raw _ ψ) = 0 := by
  by_contra! he
  exact hx (scaled_trace_symbol a hs q hd hr hn hv hL hu he hm)

theorem scaled_trace_contract {ξ : Box (rank S)}
    (hx : ∀ U ∈ 𝓝 ξ, ∃ ψ : 𝓢(Box (rank S), ℂ), tsupport ψ ⊆ U ∧ M (raw _ ψ) ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : S.G, ∀ i : Fin (rank S),
      ‖∑ j, ξ j * (coordinates d).adjoint g (axis i) j‖ < ε := by
  obtain ⟨g,hg⟩ := chart_contraction (S := S) (ξ := ξ) (neg_ne_zero.mpr phase_ne)
    (fun _ hm _ ↦ scaled_trace_symbol a hs q hd hr hn hv hL hu hx hm) he
  exact ⟨g,fun i ↦ hg i _ ((coordinates d).adjoint_spec g (axis i))⟩

end BMSZ.Howe.Scale
