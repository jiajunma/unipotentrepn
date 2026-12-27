import CombUnipotent.Analysis.WeakSmoothLimit

/-!
# Removing the K-finite condition for the split oscillator bounds

The maximum of the continuous coefficient norm over the compact double
coset is itself continuous. This avoids any additional measurability
hypothesis on the Cartan coordinate map.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} [CompactSpace K]

def cosetSup (K : Subgroup G) (f : G → ℂ) (g : G) : ℝ :=
  sSup (Set.range fun p : K × K ↦ ‖f ((p.1 : G)⁻¹ * g * p.2)‖)

theorem continuous_cosetSup (K : Subgroup G) [CompactSpace K] {f : G → ℂ}
    (hf : Continuous f) : Continuous (cosetSup K f) := by
  have h := isCompact_univ.continuous_sSup
    (f := fun g : G ↦ fun p : K × K ↦ ‖f ((p.1 : G)⁻¹ * g * p.2)‖)
    (show Continuous fun z : G × K × K ↦ ‖f ((z.2.1 : G)⁻¹ * z.1 * z.2.2)‖ by fun_prop)
  simp only [Set.image_univ] at h
  exact h

theorem le_cosetSup {f : G → ℂ} (hf : Continuous f) (g : G) (k l : K) :
    ‖f ((k : G)⁻¹ * g * l)‖ ≤ cosetSup K f g :=
  le_csSup (isCompact_range (show Continuous fun p : K × K ↦
    ‖f ((p.1 : G)⁻¹ * g * p.2)‖ by fun_prop)).bddAbove ⟨(k,l),rfl⟩

namespace Data
variable [MeasurableSpace G] [BorelSpace G] {dg : Measure G}
  {s : Kind} {n d N : ℕ} {μ : ℝ} (D : Data dg s n d N μ)

theorem coset_last
    (hK : ∀ g, ∀ k l : K, mass (D.T.coord ((k : G)⁻¹ * g * l)) = mass (D.T.coord g))
    {a : G → ℂ} (ha : Continuous a) (hk : D.Last a) :
    D.Last (fun g ↦ (cosetSup K a g : ℂ)) := by
  obtain ⟨_,c,hc,h⟩ := hk
  refine ⟨(Complex.continuous_ofReal.comp (continuous_cosetSup K ha)).measurable,c,hc,?_⟩
  intro g
  have hn : 0 ≤ cosetSup K a g := (norm_nonneg _).trans (le_cosetSup ha g 1 1)
  rw [Complex.norm_real,Real.norm_of_nonneg hn]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p,rfl⟩
  simpa only [hK] using h ((p.1 : G)⁻¹ * g * p.2)

theorem product_coset
    (hK : ∀ g, ∀ k l : K, mass (D.T.coord ((k : G)⁻¹ * g * l)) = mass (D.T.coord g))
    {f a : G → ℂ} (hf : D.First f) (ha : Continuous a) (hk : D.Last a) :
    ∃ b : G → ℝ, Integrable b dg ∧ ∀ g, ∀ k l : K,
      ‖f g * a ((k : G)⁻¹ * g * l)‖ ≤ b g := by
  refine ⟨_,(D.product hf (D.coset_last hK ha hk)).norm,fun g k l ↦ ?_⟩
  rw [norm_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg ((norm_nonneg _).trans (le_cosetSup ha g k l))]
  exact mul_le_mul_of_nonneg_left (le_cosetSup ha g k l) (norm_nonneg _)

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [dg.IsHaarMeasure] [dg.IsInvInvariant]
  [MeasurableSpace K] [BorelSpace K] {dk : Measure K}
  [IsProbabilityMeasure dk] [dk.IsOpenPosMeasure]
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action G Q}
  {r : ℕ} {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [CompleteSpace P] {π : Action G P}

theorem hls_of_mass (X : XiFormula dk (fun g ↦ D.Ξ (D.T.coord g)))
    (hK : ∀ g, ∀ k l : K, mass (D.T.coord ((k : G)⁻¹ * g * l)) = mass (D.T.coord g))
    (hπ : ∀ z, Continuous fun g ↦ π g z)
    (hτ : ∀ z, Continuous fun g ↦ τ g z) (hw : WeakRegular dg τ)
    (u : Fin r → P) (v : Fin r → Q)
    (hf : ∀ i j, D.First (coeff π (u i) (u j)))
    (hk : ∀ i j, D.Last (coeff τ (v i) (v j))) :
    Integrable (gram π τ u v) dg ∧ Nonnegative (∫ g, gram π τ u v g ∂dg) :=
  X.hls_unaveraged hπ hτ hw u v (fun i j ↦ D.weighted (hf i j))
    (fun i j ↦ D.product_coset hK (hf i j) (continuous_const.inner (hτ (v j))) (hk i j))

theorem hls_of_cartan (X : XiFormula dk (fun g ↦ D.Ξ (D.T.coord g)))
    (hK : ∀ g, ∀ k l : K, D.T.coord ((k : G) * g * l) = D.T.coord g)
    (hπ : ∀ z, Continuous fun g ↦ π g z)
    (hτ : ∀ z, Continuous fun g ↦ τ g z) (hw : WeakRegular dg τ)
    (u : Fin r → P) (v : Fin r → Q)
    (hf : ∀ i j, D.First (coeff π (u i) (u j)))
    (hk : ∀ i j, D.Last (coeff τ (v i) (v j))) :
    Integrable (gram π τ u v) dg ∧ Nonnegative (∫ g, gram π τ u v g ∂dg) :=
  D.hls_of_mass X (fun g k l ↦ congrArg mass (hK g k⁻¹ l)) hπ hτ hw u v hf hk

end Data
end BMSZ.Analysis.Positive
