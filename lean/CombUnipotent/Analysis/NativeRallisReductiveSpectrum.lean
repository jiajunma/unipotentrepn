import CombUnipotent.Analysis.NativeRallisReductiveEquation
import CombUnipotent.Howe.TraceSpectrum

/-! # Localization of the limiting distribution by the trace symbols -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep QuotientDual StarExact.Decay
open Symplectic.RadialGrowth Compact MeasureTheory Filter Topology
open BMSZ.Analysis.Heisenberg.Fourier FourierTransform
open scoped Classical SchwartzMap LineDeriv InnerProductSpace

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}

theorem continuous_symbol (b : Frame V n) (c : ℂ) (m : ℕ) :
    Continuous (fun ξ : Box n ↦ b.symbol ξ c m) := by
  unfold Frame.symbol traceWords
  apply continuous_finsetSum
  intro w _
  have h : Continuous (fun ξ : Box n ↦ fun j ↦ c * (ξ j : ℂ)) :=
    continuous_pi fun j ↦ continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_apply j))
  simp only [smul_eq_mul]
  exact continuous_const.mul ((continuous_letters w).comp h)

variable
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)}
  [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace K]
  {D : Fin n → E →L[ℂ] E} [FiniteDimensional ℝ R]
  (a : CW d π) (hd : ∀ i, Generates π (M.chart.d i) (D i))
  {κ : Type*} {l : Filter κ} [l.NeBot] {r : κ → ℂ}
  (L : κ → 𝓢(Box n, ℂ) → Module.End ℂ E →ₗ[ℂ] ℂ)
  (Λ : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ)
  (B : List (Fin n) → 𝓢(Box n, ℂ) → 𝓢(Box n, ℂ))
  (hr : Tendsto r l (𝓝 0))
  (hb : ∀ w φ ξ, raw _ (B w φ) ξ = evalList (frequencies ξ) w * raw _ φ ξ)
  (hu : ∀ w φ, Tendsto (fun i ↦ r i ^ w.length *
    L i φ (evalList (fun j ↦ (D j).toLinearMap) w)) l (𝓝 (Λ (B w φ))))

include a hd hr hb hu

theorem trace_localization (φ : 𝓢(Box n, ℂ))
    (hφ : HasCompactSupport (raw _ φ)) {m : ℕ} (hm : 0 < m)
    (hn : ∀ ξ ∈ tsupport (raw _ φ), c.symbol ξ phase m ≠ 0) :
    Λ φ = 0 := by
  obtain ⟨k,_,he⟩ := a.trace_equation hd hm
  refine he.localized L Λ B hr hb hu φ hφ fun ξ hξ ↦ ?_
  rw [Pi.pow_apply]
  exact pow_ne_zero k (hn _ hξ)

theorem spectrum_symbol {ξ : Box n} (h : ξ ∈ localSpectrum Λ)
    {m : ℕ} (hm : 0 < m) : c.symbol ξ phase m = 0 := by
  by_contra hh
  have ho := isOpen_ne_fun (continuous_symbol c phase m) continuous_const
    (g := fun _ ↦ 0)
  obtain ⟨φ,hφ,hs,hne⟩ := h _ (ho.mem_nhds hh)
  exact hne (trace_localization a hd L Λ B hr hb hu φ hφ hm fun _ hx ↦ hs hx)

end BMSZ.Analysis.OpenCell.Reductive
