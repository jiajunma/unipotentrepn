import CombUnipotent.Annihilator.SeriesRayDiagonalFibre
import CombUnipotent.Annihilator.SeriesRayChoices
import CombUnipotent.Annihilator.SeriesRayChoiceSpectrum
import CombUnipotent.Annihilator.SeriesProbeSeries
import CombUnipotent.Annihilator.SeriesLimitCoordinates
import CombUnipotent.Annihilator.SeriesReductionFibre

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

/-- Apply the ordered product formula with a common residual approximation. -/
theorem ray_choice_diagonal_fibre [Finite L]
    (M : RealLabels S Γ) (c : Central R₀) (lam : B.Weight) (μ : Q₀.Q)
    (hf : FiniteReal M)
    (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ)
    (hR : ∀ i (k : List Γ), PairSeries (f i) M.obj ⊤ k → ∀ x, ((k.map M.obj).map (fun Y => R Y x)).sum = R (f i) x)
    (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over (c.χ (lam + μ.val)) J → J = I)
    (hg : ∀ i, Generalized (c.χ (lam + μ.val)) (f i).M)
    (hz : ∀ i, ∀ z : Z, ∀ v, (f i).action z.val v = χ z • v)
    (hv : ∀ i, D.pbw.variety (f i).M.ann ⊆ D.pbw.variety I)
    (hI : Over (c.χ (lam + μ.val)) I)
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
    (hD₁ : ∀ t : D₁.U × S₁.K.G, ∃ (q : θ → τ) (a : ∀ i, θ → Module.End ℂ (U₁ i)),
      (∀ i y, φ i (q y) = LinearMap.trace ℂ (U₁ i) (a i y)) ∧
      ∀ i j, Tendsto (fun y ↦ (finBasis ℂ (U₁ i)).repr (a i y (finBasis ℂ (U₁ i) j)) j) l₁
        (𝓝 ((finBasis ℂ (U₁ i)).repr (p₁ i ((orderedTuple Y₁ t i) (e₁ i (finBasis ℂ (U₁ i) j)))) j)))
    (ho : ∀ i, ∃ x, 0 < R (f i) x)
    (ha : ∀ i x, R (f i) x ≤ 1)
    (hs : ∀ i j a, reductionOccurs M (f i) a → reductionOccurs M (f j) a → ∀ x, 0 < R (f i) x ↔ 0 < R (f j) x)
    (hp : ∀ V : HCModule S, Member I Z χ V → ∃ x, 0 < R V x)
    (hb : Nat.card (irreducibles M c lam (D.pbw.variety I) μ) ≤ Nat.card L) :
    ∃ hm : ∀ i, Member I Z χ (f i), ∃ e : L ≃ Classes I Z χ, ∀ i, e i = toClass I Z χ (f i) (hm i) := by
  letI := Fintype.ofFinite L
  have hφ : LinearIndependent ℂ φ :=
    limit_coordinates l₁ φ Y₁ hs₁ hd₁ e₁ p₁ hp₁ hn₁ hD₁
  have ht' : ∀ i y s, ∀ᶠ t in atTop,
      T₀ y s t (reductionColumn M hf (f i)) =
        φ (r i) y * raySeries (m i) (d i) (e i) a₀ b₁ (c₀ i) s t := by
    intro i y s
    filter_upwards [ht i y s] with t h
    rw [probe_series M hf (T₀ y s t) (reduction_filtration M hf (f i))]
    exact h
  have hli : LinearIndependent ℂ (fun i ↦ reductionColumn M hf (f i)) :=
    ray_choice_spectrum (fun i ↦ reductionColumn M hf (f i)) a₀ b₁ r φ m d e c₀ T₀
      hn hc₀ ht' hd hφ
  exact reduction_fibre M c lam μ hf f R hR hc hu hg hz hv hI hli ho ha hs hp hb

end BMSZ.Counting.Continuation.AV.Packet
