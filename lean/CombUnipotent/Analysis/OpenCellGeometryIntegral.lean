import CombUnipotent.Analysis.OpenCellGeometrySlice

/-! # Absolute convergence of the scalar pairing in the compact quotient coordinates -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Filter

variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H Y F W χ ρ}
  {P V Z X ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup P] [Module ℂ P] [TopologicalSpace P] [IsTopologicalAddGroup P]
  {A : G → V →L[ℝ] V} {q : P →L[ℂ] F}

variable [ContinuousConstSMul ℂ F] {K : Picture M X}

omit [CompactSpace X] in
theorem Picture.scalar_bound (J : JetChart M A q X Z) (hL : ∀ f, J.L f = f)
    (hY : J.base = K.base) (hs : Function.Surjective q) (ho : IsOpenMap q)
    (n : ℕ) : ∃ p : Seminorm ℂ F, Continuous p ∧
      ∀ g x f, ‖K.restrict f g x‖ ≤ p f * (height A g⁻¹ ^ n)⁻¹ := by
  obtain ⟨p,hp,h⟩ := restriction_bound A q hs ho (fun _ : Unit ↦ J.D)
    (fun _ g x ↦ (A g,J.z g x)) (by
      intro i g x
      rw [Prod.norm_mk]
      exact le_max_left ..) (fun _ g x f ↦ M.value (J.L f) (M.a g (J.base x)))
    (fun _ ↦ J.chart) n
  exact ⟨p,hp,fun g x f ↦ by simpa only [Picture.restrict,hY,hL] using h () g⁻¹ x f⟩

variable [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
  [MeasurableSpace G] {μ : Measure G} [SFinite μ] [MeasurableInv G] [μ.IsInvInvariant]
  {n : ℕ} {D : Coord n → ℝ} {a b η : ℝ} {T : Cartan μ D}

omit [CompactSpace X] in
theorem Picture.scalar_integrable (J : JetChart M A q X Z) (hL : ∀ f, J.L f = f)
    (hY : J.base = K.base) (hs : Function.Surjective q) (ho : IsOpenMap q)
    (he : Expands T A) (hm : Measurable (height A)) (hd : Density a b η D) (hb : 0 ≤ b)
    (f : F) (h : AEStronglyMeasurable (fun z : X × G ↦ K.restrict f z.2 z.1) (ν.prod μ)) :
    Integrable (fun z : X × G ↦ K.restrict f z.2 z.1) (ν.prod μ) ∧
    ∃ C : ℝ, ∀ z : X × G, ‖K.restrict f z.2 z.1‖ ≤ C := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*a*η+1)
  obtain ⟨p,_,hp⟩ := Picture.scalar_bound J hL hY hs ho (n*k)
  obtain ⟨r,_,hr⟩ := Picture.scalar_bound J hL hY hs ho 0
  exact ⟨(((he.volume hm hd hb hk.le).comp_inv.comp_snd ν).const_mul (p f)).mono' h
    (Eventually.of_forall fun z ↦ hp z.2 z.1 f),r f,fun z ↦ by simpa using hr z.2 z.1 f⟩

section Cell
variable {Ω F₀ F₁ : Type*} [MeasurableSpace Ω] {m : Measure Ω}
  {π : X × G → Ω} {f : F₀ → G → X → ℂ} {f' : F₁ → G → X → ℂ}

omit [CompactSpace X] [TopologicalSpace X] [MeasurableInv G] [μ.IsInvInvariant] in
/-- The density is read in the chosen trivialization on the quotient.
The compact-times-Haar parametrization need not be one-to-one. -/
theorem cell_formula (χ : G →* ℂ) (hp : MeasurePreserving π (ν.prod μ) m)
    (density : F₀ → F₁ → Ω → ℂ)
    (hd : ∀ u v, AEStronglyMeasurable (density u v) m)
    (horb : ∀ u v, ∀ᵐ z ∂ν.prod μ, density u v (π z) = f u z.2 z.1 * f' v z.2 z.1)
    (hint : ∀ u, Integrable (fun z : X × G ↦ f u z.2 z.1) (ν.prod μ))
    (hmeas : ∀ v, AEStronglyMeasurable (fun z : X × G ↦ f' v z.2 z.1) (ν.prod μ))
    (hbd : ∀ v, ∃ C : ℝ, ∀ z : X × G, ‖f' v z.2 z.1‖ ≤ C)
    (T : G → F₀ → F₀) (hT : ∀ g u h x, f (T g u) h x = χ g * f u (g⁻¹*h) x)
    (u v g) :
    Integrable (density (T g u) v) m ∧
      (∫ y, density (T g u) v y ∂m) = sectionPair χ (f u) (f' v) μ ν g := by
  obtain ⟨C,hC⟩ := hbd v
  have hi := (hint (T g u)).mul_bdd (hmeas v) (Eventually.of_forall hC)
  have hm : AEStronglyMeasurable (density (T g u) v) (Measure.map π (ν.prod μ)) :=
    hp.map_eq.symm ▸ hd _ _
  have hj : Integrable (density (T g u) v ∘ π) (ν.prod μ) :=
    hi.congr (EventuallyEq.symm (horb (T g u) v))
  refine ⟨by
    rw [← hp.map_eq]
    exact (integrable_map_measure hm hp.measurable.aemeasurable).mpr hj,?_⟩
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm,integral_congr_ae (horb _ _),
    integral_prod _ hi]
  simp only [sectionPair,hT]

end Cell

end BMSZ.Analysis.OpenCell.Induction
