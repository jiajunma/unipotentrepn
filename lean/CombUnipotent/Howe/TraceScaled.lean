import CombUnipotent.Howe.TraceWindow
import CombUnipotent.Howe.TraceWitness

/-! # From one scalar limit to the Fourier equations for every word -/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Heisenberg.Fourier MeasureTheory Filter Topology
open scoped Classical SchwartzMap

variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {n : ℕ} {c : Coordinates G B n}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)} (hs : ∀ x, Continuous fun g ↦ π g x)

variable [T2Space E] (q : Controlled π) {D : Fin n → E →L[ℂ] E}
  {κ : Type*} {l : Filter κ} [l.NeBot] {r : κ → ℝ}
  {v : κ → E} {L : κ → E →L[ℂ] ℂ} {M : 𝓢(Box n, ℂ) → ℂ}

theorem scaled_tests (hd : ∀ i, Generates π (c.d i) (D i))
    (hr : Tendsto r l (𝓝 0)) (hn : ∀ᶠ i in l, r i ≠ 0)
    (hv : ∀ i, q.p (v i) = 1) (hL : ∀ i x, ‖L i x‖ ≤ q.p x)
    (hu : ∀ φ, Tendsto (fun i ↦ L i ((Window.unit c).smear hs (r i) φ (v i))) l (𝓝 (M φ)))
    (w : List (Fin n)) (φ : 𝓢(Box n, ℂ)) :
    Tendsto (fun i ↦ (r i : ℂ)^w.length *
      testOperator (L i) ((Window.unit c).smear hs (r i) φ (v i))
        (evalList (fun j ↦ (D j).toLinearMap) w)) l
      (𝓝 (limitFunctional hs hu (signedJets w φ))) := by
  simp only [test_product,signedJets,map_smul,smul_eq_mul]
  simpa only [Window.unit_zero,one_mul] using!
    scaled_word hs q hd hr hn hv hL hu (Window.unit c) φ w

omit [T2Space E] in
theorem scaled_witness (hv : ∀ i, q.p (v i) = 1) (hL : ∀ i x, ‖L i x‖ ≤ q.p x)
    (hu : ∀ φ, Tendsto (fun i ↦ L i ((Window.unit c).smear hs (r i) φ (v i))) l (𝓝 (M φ)))
    (he : ∃ φ, M φ ≠ 0) :
    ∃ ξ : Box n, ∀ U ∈ 𝓝 ξ, ∃ ψ : 𝓢(Box n, ℂ),
      HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧ M (raw n ψ) ≠ 0 := by
  refine forward_witness (limitFunctional hs hu) (window_limit_continuous hs hu q hv hL) ?_
  obtain ⟨φ,hφ⟩ := he
  exact fun e ↦ hφ (DFunLike.congr_fun e φ)

end BMSZ.Howe.Scale
