import CombUnipotent.Analysis.OpenCellVector

/-!
# Uniform estimates for open-cell sections

We separate compactly supported sections from general rapidly decreasing
sections. Properness pulls the former back to a common compact set as the
compact factor varies. For the latter the required volume estimate is
integrability of one negative power of a height.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory MeasureTheory.Measure

variable {G X E F : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure G}
  {χ : G →* ℂ} {f : G → X → ℂ} {u : G → E}

/-- Polynomial growth of the orbit and an inverse-power bound for the section. -/
theorem controlled_of_decay (hχ : ∀ g, χ g * χ g = 1)
    (hm : ∀ x, AEStronglyMeasurable (vector χ f u x) μ)
    {d : G → ℝ} (hd : ∀ g, 0 < d g) {m k : ℕ}
    (hvol : Integrable (fun g ↦ (d g ^ k)⁻¹) μ)
    {A C : ℝ} (hA : 0 ≤ A)
    (hu : ∀ g, ‖u g‖ ≤ C * d g ^ m)
    (hf : ∀ g x, ‖f g⁻¹ x‖ ≤ A * (d g ^ (m + k))⁻¹) :
    Controlled μ χ f u := by
  apply controlled_of_bound hχ hm (hvol.const_mul (A*C))
  intro x g
  refine (mul_le_mul (hf g x) (hu g) (norm_nonneg _)
    (mul_nonneg hA (inv_nonneg.mpr (pow_nonneg (hd g).le _)))).trans ?_
  rw [pow_add,mul_inv]
  have h : (d g ^ m)⁻¹ * d g ^ m = 1 := inv_mul_cancel₀ (pow_ne_zero _ (hd g).ne')
  calc
    _ = A * C * (d g ^ k)⁻¹ * ((d g ^ m)⁻¹ * d g ^ m) := by ring
    _ ≤ _ := by rw [h,mul_one]

variable [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace X]

omit [MeasurableSpace G] in
theorem vector_continuous (hc : Continuous χ) (hf : Continuous (Function.uncurry f))
    (hu : Continuous u) :
    Continuous (fun p : G × X ↦ vector χ f u p.2 p.1) :=
  ((hc.comp continuous_fst).mul
    (hf.comp (continuous_fst.inv.prodMk continuous_snd))).smul (hu.comp continuous_fst)

variable [T2Space G] [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ] [CompactSpace X]

/-- A common compact support in the group coordinate suffices for all slices. -/
theorem controlled_of_supported (hc : Continuous χ) (hf : Continuous (Function.uncurry f))
    (hu : Continuous u) {S : Set G} (hS : IsCompact S)
    (hs : ∀ g x, f g x ≠ 0 → g ∈ S) : Controlled μ χ f u := by
  let K := (Inv.inv : G → G) ⁻¹' S
  have hK : IsCompact K := (Homeomorph.inv G).isProperMap.isCompact_preimage hS
  have hV := vector_continuous hc hf hu
  have hz (x : X) (g : G) (hg : g ∉ K) : vector χ f u x g = 0 := by
    have h : f g⁻¹ x = 0 := by_contra fun hn ↦ hg (hs _ _ hn)
    simp [vector,scalar,h]
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_univ (X := X))).exists_bound_of_continuousOn
    hV.continuousOn
  refine ⟨fun x ↦ ?_,K.indicator (fun _ ↦ C),?_,fun x g ↦ ?_⟩
  · have h : Continuous (vector χ f u x) := hV.comp (continuous_id.prodMk continuous_const)
    have hsupp : HasCompactSupport (vector χ f u x) :=
      HasCompactSupport.of_support_subset_isCompact hK
        (fun g hg ↦ by_contra fun hn ↦ hg (hz x g hn))
    exact (h.integrable_of_hasCompactSupport hsupp).aestronglyMeasurable
  · exact (integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_const hK.measure_lt_top.ne)
  · by_cases hg : g ∈ K
    · rw [Set.indicator_of_mem hg]
      exact hC (g,x) ⟨hg,Set.mem_univ x⟩
    · simp [Set.indicator_of_notMem hg,hz x g hg]

/-- A proper orbit map yields a common compact support even after all compact
translates. Only the support of the section on the quotient is needed. -/
theorem controlled_of_proper {Y : Type*} [TopologicalSpace Y]
    (hc : Continuous χ) (hf : Continuous (Function.uncurry f)) (hu : Continuous u)
    {j : G → Y} (hj : IsProperMap j)
    {act undo : Y → X → Y} (hc' : Continuous (Function.uncurry undo))
    (hact : ∀ y x, undo (act y x) x = y) {Z : Set Y} (hZ : IsCompact Z)
    (hs : ∀ g x, f g x ≠ 0 → act (j g) x ∈ Z) :
    Controlled μ χ f u := by
  have hK := (hZ.prod (isCompact_univ (X := X))).image hc'
  apply controlled_of_supported hc hf hu (hj.isCompact_preimage hK)
  intro g x hn
  exact ⟨(act (j g) x,x),⟨hs g x hn,Set.mem_univ x⟩,hact _ _⟩

end BMSZ.Analysis.OpenCell
