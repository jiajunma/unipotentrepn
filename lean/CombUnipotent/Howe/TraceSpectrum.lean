import CombUnipotent.Howe.TraceLocalization

/-!
# Support of the limiting functionals in the real characteristic set

Test the Fourier support locally by compactly supported smooth
functions on frequency space. No continuity of the limit functional
is needed for the local implication.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Heisenberg.Fourier FourierTransform
open Filter Topology
open scoped Classical SchwartzMap LineDeriv InnerProductSpace

variable {n : ℕ}
open scoped Matrix.Norms.Operator
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup

def localSpectrum (M : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ) : Set (Box n) :=
  {ξ | ∀ U ∈ 𝓝 ξ, ∃ φ : 𝓢(Box n, ℂ), HasCompactSupport (raw n φ) ∧
    tsupport (raw n φ) ⊆ U ∧ M φ ≠ 0}

variable {S : ClassicalGroup} {d : S.CoverData}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] {π : S.G →* (E →L[ℂ] E)}
  {D : Fin (rank S) → E →L[ℂ] E}
  (a : CasselmanWallach d π) (hd : ∀ i, Generates π ((coordinates d).d i) (D i))
  {κ : Type*} {l : Filter κ} [l.NeBot] {r : κ → ℂ}
  (L : κ → 𝓢(Box (rank S), ℂ) → Module.End ℂ E →ₗ[ℂ] ℂ)
  (M : 𝓢(Box (rank S), ℂ) →ₗ[ℂ] ℂ)
  (B : List (Fin (rank S)) → 𝓢(Box (rank S), ℂ) → 𝓢(Box (rank S), ℂ))
  (hr : Tendsto r l (𝓝 0))
  (hb : ∀ w φ ξ, raw _ (B w φ) ξ = evalList (frequencies ξ) w * raw _ φ ξ)
  (hu : ∀ w φ, Tendsto (fun i ↦ r i ^ w.length *
    L i φ (evalList (fun j ↦ (D j).toLinearMap) w)) l (𝓝 (M (B w φ))))

include a hd hr hb hu

theorem trace_localization (φ : 𝓢(Box (rank S), ℂ))
    (hφ : HasCompactSupport (raw _ φ)) {m : ℕ} (hm : 0 < m)
    (hn : ∀ ξ ∈ tsupport (raw _ φ), symbol S.sig (realBasis S) ξ phase m ≠ 0) :
    M φ = 0 := by
  obtain ⟨k,_,he⟩ := chart_equation a hd hm
  refine he.localized L M B hr hb hu φ hφ fun ξ hξ ↦ ?_
  rw [Pi.pow_apply]
  exact pow_ne_zero k (hn _ hξ)

theorem spectrum_symbol {ξ : Box (rank S)} (h : ξ ∈ localSpectrum M)
    {m : ℕ} (hm : 0 < m) : symbol S.sig (realBasis S) ξ phase m = 0 := by
  by_contra hh
  have ho := isOpen_ne_fun (continuous_symbol (realBasis S) phase m) continuous_const
    (g := fun _ ↦ 0)
  obtain ⟨φ,hφ,hs,hne⟩ := h _ (ho.mem_nhds hh)
  exact hne (trace_localization a hd L M B hr hb hu φ hφ hm fun _ hx ↦ hs hx)

theorem spectrum_contract {ξ : Box (rank S)} (h : ξ ∈ localSpectrum M) :
    (0 : Box (rank S)) ∈ closure (Set.range fun g : S.G ↦ coaction (realBasis S) g ξ) :=
  contract_covector _ phase_ne fun _ hm _ ↦ spectrum_symbol a hd L M B hr hb hu h hm

end BMSZ.Howe.Scale
