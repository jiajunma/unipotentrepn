import CombUnipotent.Annihilator.SeriesSpectrumDiagonalFibre
import CombUnipotent.Annihilator.SeriesRaySpectrum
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

/-- Use the full chamber expansion with a common residual approximation. -/
theorem ray_diagonal_fibre [Finite L]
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
      T₀ y s t (reductionColumn M hf (f i)) = φ (r i) y *
        (∑ k ∈ u i, v₁ i k s t *
          ((Real.exp (axisLog a₁ b₁ (x₁ i k) t) : ℝ) : ℂ)) := by
    intro i y s
    filter_upwards [ht i y s] with t h
    rw [probe_series M hf (T₀ y s t)
      (reduction_filtration M hf (f i))]
    exact h
  have hli := ray_spectrum (fun i ↦ reductionColumn M hf (f i))
    a₁ b₁ r φ u x₁ v₁ c₁ w F₀ T₀ he hcoef hmn ht' a₀ m q c₀
    hterm hc₀ hq hw hslots hd hφ
  exact reduction_fibre M c lam μ hf f R hR hc hu hg hz hv hI hli
    ho ha hs hp hb

end BMSZ.Counting.Continuation.AV.Packet
