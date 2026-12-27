import CombUnipotent.Analysis.OpenCellFrechetSpace

/-!
# Uniform control for Fréchet-valued open-cell averages

Both compact support on the inducing quotient and rapid decay after
pullback supply majorants. The growth degree can depend on the seminorm.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Frechet
open MeasureTheory
open scoped Classical

variable {G X E : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {χ : G →* ℂ} {f : G → X → ℂ} {u : G → E}

/-- The integrand defining the two open-cell averages. -/
def weighted (χ : G →* ℂ) (f : G → X → ℂ) (u : G → E) (x : X) (g : G) : E :=
  scalar χ f x g • u g

omit [MeasurableSpace G] [TopologicalSpace E] in
theorem seminorm_weighted (hχ : ∀ g, χ g * χ g = 1)
    (p : Seminorm ℂ E) (x : X) (g : G) :
    p (weighted χ f u x g) = ‖f g⁻¹ x‖ * p (u g) := by
  rw [weighted,map_smul_eq_mul,scalar,norm_mul,norm_chi hχ,one_mul]

/-- Polynomial orbit growth and rapid decay only need a common integrable
inverse height power. -/
theorem dominated_of_decay (hχ : ∀ g, χ g * χ g = 1)
    (hm : ∀ x, StronglyMeasurable (weighted χ f u x))
    {d : G → ℝ} (hd : ∀ g, 0 < d g) {k : ℕ}
    (hvol : Integrable (fun g ↦ (d g ^ k)⁻¹) μ)
    (hu : ∀ p : Seminorm ℂ E, Continuous p →
      ∃ (m : ℕ) (C : ℝ), ∀ g, p (u g) ≤ C * d g ^ m)
    (hf : ∀ n : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ g x, ‖f g⁻¹ x‖ ≤ A * (d g ^ n)⁻¹) :
    Dominated μ (weighted χ f u) := by
  refine ⟨hm,fun p hp ↦ ?_⟩
  obtain ⟨m,C,hC⟩ := hu p hp
  obtain ⟨A,hA,hf'⟩ := hf (m+k)
  refine ⟨_,hvol.const_mul (A*C),fun x g ↦ ?_⟩
  rw [seminorm_weighted hχ]
  refine (mul_le_mul (hf' g x) (hC g) (apply_nonneg _ _)
    (mul_nonneg hA (inv_nonneg.mpr (pow_nonneg (hd g).le _)))).trans ?_
  rw [pow_add,mul_inv]
  have h : (d g ^ m)⁻¹ * d g ^ m = 1 := inv_mul_cancel₀ (pow_ne_zero _ (hd g).ne')
  calc
    _ = A * C * (d g ^ k)⁻¹ * ((d g ^ m)⁻¹ * d g ^ m) := by ring
    _ ≤ _ := by rw [h,mul_one]

variable [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace X] [ContinuousSMul ℂ E]

omit [MeasurableSpace G] in
theorem weighted_continuous (hc : Continuous χ) (hf : Continuous (Function.uncurry f))
    (hu : Continuous u) :
    Continuous (fun z : G × X ↦ weighted χ f u z.2 z.1) :=
  ((hc.comp continuous_fst).mul
    (hf.comp (continuous_fst.inv.prodMk continuous_snd))).smul (hu.comp continuous_fst)

variable [T2Space G] [OpensMeasurableSpace G] [SecondCountableTopology G]
  [TopologicalSpace.PseudoMetrizableSpace E] [IsFiniteMeasureOnCompacts μ] [CompactSpace X]

theorem dominated_of_supported (hc : Continuous χ) (hf : Continuous (Function.uncurry f))
    (hu : Continuous u) {S : Set G} (hS : IsCompact S)
    (hs : ∀ g x, f g x ≠ 0 → g ∈ S) : Dominated μ (weighted χ f u) := by
  let K := (Inv.inv : G → G) ⁻¹' S
  have hK : IsCompact K := (Homeomorph.inv G).isProperMap.isCompact_preimage hS
  have hv := weighted_continuous hc hf hu
  have hz (x : X) (g : G) (hg : g ∉ K) : weighted χ f u x g = 0 := by
    have h : f g⁻¹ x = 0 := by_contra fun hn ↦ hg (hs _ _ hn)
    simp [weighted,scalar,h]
  refine ⟨fun x ↦ ?_,fun p hp ↦ ?_⟩
  · have h : Continuous (weighted χ f u x) := hv.comp (continuous_id.prodMk continuous_const)
    exact h.stronglyMeasurable
  · obtain ⟨C,hC⟩ := (hK.prod (isCompact_univ (X := X))).exists_bound_of_continuousOn
      (hp.comp hv).continuousOn
    refine ⟨K.indicator (fun _ ↦ C),?_,fun x g ↦ ?_⟩
    · exact (integrable_indicator_iff hK.measurableSet).mpr
        (integrableOn_const hK.measure_lt_top.ne)
    · by_cases hg : g ∈ K
      · rw [Set.indicator_of_mem hg]
        exact (Real.le_norm_self _).trans (hC (g,x) ⟨hg,Set.mem_univ x⟩)
      · simp [Set.indicator_of_notMem hg,hz x g hg]

theorem dominated_of_proper {Y : Type*} [TopologicalSpace Y]
    (hc : Continuous χ) (hf : Continuous (Function.uncurry f)) (hu : Continuous u)
    {j : G → Y} (hj : IsProperMap j)
    {act undo : Y → X → Y} (hc' : Continuous (Function.uncurry undo))
    (hact : ∀ y x, undo (act y x) x = y) {Z : Set Y} (hZ : IsCompact Z)
    (hs : ∀ g x, f g x ≠ 0 → act (j g) x ∈ Z) :
    Dominated μ (weighted χ f u) := by
  have hK := (hZ.prod (isCompact_univ (X := X))).image hc'
  apply dominated_of_supported hc hf hu (hj.isCompact_preimage hK)
  intro g x hn
  exact ⟨(act (j g) x,x),⟨hs g x hn,Set.mem_univ x⟩,hact _ _⟩

end BMSZ.Analysis.OpenCell.Frechet
