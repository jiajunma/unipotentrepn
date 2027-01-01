import CombUnipotent.Annihilator.SeriesRayIntrinsic
import CombUnipotent.Annihilator.SeriesRayChoices
import CombUnipotent.Annihilator.SeriesRayChoiceSpectrum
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
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000

/-- The exact ordered product formula separates the composition classes. -/
theorem ray_choice_intrinsic [Finite L] (M : RealLabels S Γ)
    (hf : FiniteReal M)
    (f : L → HCModule S)
    (a₀ : ι → ℕ)
    (b₁ : ι → ℝ)
    (r : L → β)
    (φ : β → τ → ℂ)
    (m d : L → Fin n → ℕ)
    (e : ∀ i, ι ≃ raySlots (raySize (m i) (d i)))
    (c₀ : L → ℂ)
    (T₀ : τ → (ι → Bool) → ℝ → KGroup Γ →ₗ[ℂ] ℂ)
    (hn : ∀ i j, a₀ j = rayHeight (raySize (m i) (d i)) (e i j))
    (hc₀ : ∀ i, c₀ i ≠ 0)
    (ht : ∀ i y s, ∀ᶠ t in atTop, ((reductionList M hf (f i)).map (fun j ↦ T₀ y s t (irrBasis Γ j))).sum = φ (r i) y * raySeries (m i) (d i) (e i) a₀ b₁ (c₀ i) s t)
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
        φ (r i) y * raySeries (m i) (d i) (e i) a₀ b₁ (c₀ i) s t := by
    intro i y s
    filter_upwards [ht i y s] with t h
    rw [probe_series M hf (T₀ y s t)
      (reduction_filtration M hf (f i))]
    exact h
  exact ray_choice_spectrum (fun i ↦ reductionColumn M hf (f i))
    a₀ b₁ r φ m d e c₀ T₀ hn hc₀ ht' hd hφ

end BMSZ.Counting.Continuation.AV.Packet
