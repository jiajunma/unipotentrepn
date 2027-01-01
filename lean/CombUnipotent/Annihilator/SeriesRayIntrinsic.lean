import CombUnipotent.Annihilator.SeriesSpectrumIntrinsic
import CombUnipotent.Annihilator.SeriesRaySpectrum
import CombUnipotent.Annihilator.SeriesProbeSeries
import CombUnipotent.Annihilator.SeriesLimitPair

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket
variable {Γ : Type} {T : Γ → HCModule S} {k : List Γ} {j : Γ}
    {W W' : Submodule ℂ X.M.V} {ψ : Character D.U}
open RealProducts
variable {B : Flag D} {R₀ : B.Roots} {Q₀ : R₀.Lattice} {n : ℕ}
variable {ι κ τ Δ β : Type} [Fintype ι]
open Filter Topology
variable {A₁ : SmoothGroup} {D₁ : LieData} {F₁ : RealFormData A₁ D₁} {S₁ : RealSetting F₁}
    {θ : Type} [Fintype β] {U₁ : β → Type} [∀ i, AddCommGroup (U₁ i)]
    [∀ i, Module ℂ (U₁ i)] [∀ i, FiniteDimensional ℂ (U₁ i)]

/-- Independence of simultaneous composition classes from the chamber formula. -/
theorem ray_intrinsic [Finite L] (M : RealLabels S Γ)
    (hf : FiniteReal M)
    (f : L → HCModule S)
    (a₁ b₁ : ι → ℝ)
    (r : L → β)
    (φ : β → τ → ℂ)
    (u : L → Finset κ)
    (x₁ : L → κ → ι → ℝ)
    (v₁ : L → κ → (ι → Bool) → ℝ → ℂ)
    (c₁ : L → κ → (ι → Bool) → ℂ)
    (w : L → κ → ℂ)
    (F₀ : L → κ → Finset ι)
    (T₀ : τ → (ι → Bool) → ℝ → KGroup Γ →ₗ[ℂ] ℂ)
    (he : ∀ i k, k ∈ u i → (∑ j, (x₁ i k j) ^ 2) = (∑ j, (a₁ j) ^ 2))
    (hcoef : ∀ i k, k ∈ u i → ∀ s, Tendsto (v₁ i k s) atTop (𝓝 (c₁ i k s)))
    (hmn : ∀ i k, k ∈ u i → x₁ i k = a₁ → ∀ s, c₁ i k s = w i k * cubeWord (F₀ i k) s)
    (ht : ∀ i y s, ∀ᶠ t in atTop, ((reductionList M hf (f i)).map (fun l ↦ T₀ y s t (irrBasis Γ l))).sum = φ (r i) y *
      (∑ k ∈ u i, v₁ i k s t * ((Real.exp (axisLog a₁ b₁ (x₁ i k) t) : ℝ) : ℂ)))
    (a₀ : ι → ℕ)
    (m : L → Fin n → ℕ)
    (q : L → κ → ℕ)
    (c₀ : L → ℂ)
    (hterm : ∀ i, ((topAssignments a₁ u x₁ i)).Nonempty)
    (hc₀ : ∀ i, c₀ i ≠ 0)
    (hq : ∀ i k, k ∈ (topAssignments a₁ u x₁ i) → 0 < q i k)
    (hw : ∀ i k, k ∈ (topAssignments a₁ u x₁ i) → w i k = c₀ i * (q i k : ℂ))
    (hslots : ∀ i k, k ∈ (topAssignments a₁ u x₁ i) → ∃ e : ↥(F₀ i k) ≃ signedSlots (m i), ∀ x₁ : ↥(F₀ i k), a₀ x₁.val = signedEntry (m i) (e x₁))
    (hd : ∀ i j, m i = m j → r i = r j → i = j)
    (l₁ : Filter θ)
    [l₁.NeBot]
    (Y₁ : β → HCModule S₁)
    (hs₁ : ∀ i, (Y₁ i).Simple)
    (hd₁ : ∀ i j, (Y₁ i).Equivalent (Y₁ j) → i = j)
    (e₁ : ∀ i, U₁ i →ₗ[ℂ] (Y₁ i).M.V)
    (p₁ : ∀ i, (Y₁ i).M.V →ₗ[ℂ] U₁ i)
    (hp₁ : ∀ i x, p₁ i (e₁ i x) = x)
    (hn₁ : ∀ i, Nontrivial (U₁ i))
    (hL₁ : ∀ t, ∃ q : θ → τ, ∀ i, Tendsto (fun y ↦ φ i (q y)) l₁ (𝓝 (orderedTrace Y₁ e₁ p₁ i t))) :
    LinearIndependent ℂ (fun i ↦ reductionColumn M hf (f i)) := by
  letI := Fintype.ofFinite L
  have hφ : LinearIndependent ℂ φ :=
    limit_pair l₁ φ Y₁ hs₁ hd₁ e₁ p₁ hp₁ hn₁ hL₁
  have ht' : ∀ i y s, ∀ᶠ t in atTop,
      T₀ y s t (reductionColumn M hf (f i)) =
        φ (r i) y * (∑ k ∈ u i, v₁ i k s t *
          ((Real.exp (axisLog a₁ b₁ (x₁ i k) t) : ℝ) : ℂ)) := by
    intro i y s
    filter_upwards [ht i y s] with t h
    rw [probe_series M hf (T₀ y s t)
      (reduction_filtration M hf (f i))]
    exact h
  exact ray_spectrum (fun i ↦ reductionColumn M hf (f i)) a₁ b₁ r φ u x₁
    v₁ c₁ w F₀ T₀ he hcoef hmn ht' a₀ m q c₀ hterm hc₀ hq hw hslots hd hφ

end BMSZ.Counting.Continuation.AV.Packet
