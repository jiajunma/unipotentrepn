import CombUnipotent.Analysis.OpenCellPairing

/-!
# Vector integration for the two maps of Lemma 7.6

For Banach-valued orbit maps the averages are genuine Bochner integrals.
The measure-theoretic statement for general Fréchet spaces is the weak
pairing theorem of OpenCellPairing.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory MeasureTheory.Measure

variable {G X E F : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {μ : Measure G} {χ : G →* ℂ}
  {f f' : G → X → ℂ} {u : G → E} {v : G → F}

/-- Integrand for either of the two open-cell averages. -/
def vector (χ : G →* ℂ) (f : G → X → ℂ) (u : G → E) (x : X) (g : G) : E :=
  scalar χ f x g • u g

/-- The open-cell average on a pure tensor, evaluated on the compact factor. -/
def xi (μ : Measure G) (χ : G →* ℂ) (f : G → X → ℂ) (u : G → E) (x : X) : E :=
  ∫ g, vector χ f u x g ∂μ

omit [MeasurableSpace G] in
theorem norm_chi (hχ : ∀ g, χ g * χ g = 1) (g : G) : ‖χ g‖ = 1 := by
  have h := congrArg norm (hχ g)
  rw [norm_mul,norm_one] at h
  exact (mul_self_eq_one_iff.mp h).resolve_right
    (fun he ↦ (norm_nonneg (χ g)).not_gt (he ▸ neg_one_lt_zero))

omit [MeasurableSpace G] in
theorem norm_vector (hχ : ∀ g, χ g * χ g = 1) (x : X) (g : G) :
    ‖vector χ f u x g‖ = ‖f g⁻¹ x‖ * ‖u g‖ := by
  rw [vector,norm_smul,scalar,norm_mul,norm_chi hχ,one_mul]

/-- A uniform bound by an integrable function of the group variable. -/
def Controlled (μ : Measure G) (χ : G →* ℂ) (f : G → X → ℂ) (u : G → E) : Prop :=
  (∀ x, AEStronglyMeasurable (vector χ f u x) μ) ∧
  ∃ a : G → ℝ, Integrable a μ ∧ ∀ x g, ‖vector χ f u x g‖ ≤ a g

theorem Controlled.integrable (h : Controlled μ χ f u) (x : X) :
    Integrable (vector χ f u x) μ := by
  obtain ⟨hm,a,ha,hb⟩ := h
  exact ha.mono' (hm x) (Filter.Eventually.of_forall (hb x))

/-- A quadratic twist leaves the majorant unchanged. -/
theorem controlled_of_bound (hχ : ∀ g, χ g * χ g = 1)
    (hm : ∀ x, AEStronglyMeasurable (vector χ f u x) μ)
    {a : G → ℝ} (ha : Integrable a μ) (hb : ∀ x g, ‖f g⁻¹ x‖ * ‖u g‖ ≤ a g) :
    Controlled μ χ f u :=
  ⟨hm,a,ha,fun x g ↦ by rw [norm_vector hχ]; exact hb x g⟩

variable (B : E →L[ℂ] F →L[ℂ] ℂ)

/-- Evaluation commutes with the integral for a continuous bilinear pairing. -/
theorem xi_weak [CompleteSpace E] (h : ∀ x, Integrable (vector χ f u x) μ) :
    WeakAverage μ (fun e w ↦ B e w) (scalar χ f) u (xi μ χ f u) := by
  intro x w
  have he (g : G) : B.flip w (vector χ f u x g) = scalar χ f x g * B (u g) w := by
    rw [vector,map_smul]
    rfl
  constructor
  · simp_rw [← he]
    exact (B.flip w).integrable_comp (h x)
  · change B.flip w (∫ g, vector χ f u x g ∂μ) = _
    rw [← (B.flip w).integral_comp_comm (h x)]
    simp_rw [he]

omit [MeasurableSpace G] in
theorem paired_eq (x : X) (y z : G) :
    paired χ f f' (fun e w ↦ B e w) u v (x,y,z) =
      B (vector χ f u x y) (vector χ f' v x z) := by
  simp only [paired,vector,map_smul,smul_eq_mul]
  exact mul_left_comm _ _ _

variable [MeasurableSpace X] {ν : Measure X}

theorem paired_integrable [SFinite μ] [IsFiniteMeasure ν]
    (hm : AEStronglyMeasurable (paired χ f f' (fun e w ↦ B e w) u v) (ν.prod (μ.prod μ)))
    (hu : Controlled μ χ f u) (hv : Controlled μ χ f' v) :
    Integrable (paired χ f f' (fun e w ↦ B e w) u v) (ν.prod (μ.prod μ)) := by
  obtain ⟨_,a,ha,ha'⟩ := hu
  obtain ⟨_,b,hb,hb'⟩ := hv
  apply integrable_majorant hm (ha.const_mul ‖B‖) hb
  intro x y z
  rw [paired_eq]
  exact (B.le_opNorm₂ _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (ha' x y) (norm_nonneg B)) (hb' x z)
    (norm_nonneg _) (mul_nonneg (norm_nonneg B) ((norm_nonneg _).trans (ha' x y))))

variable [CompleteSpace E] [CompleteSpace F] [MeasurableMul₂ G] [MeasurableInv G]
  [SFinite μ] [IsFiniteMeasure ν] [IsMulLeftInvariant μ] [IsInvInvariant μ]

theorem xi_pairing (hχ : ∀ g, χ g * χ g = 1)
    (hi : ∀ h g, B (u (h * g)) (v h) = B (u g) (v 1))
    (hm : AEStronglyMeasurable (paired χ f f' (fun e w ↦ B e w) u v) (ν.prod (μ.prod μ)))
    (hu : Controlled μ χ f u) (hv : Controlled μ χ f' v)
    {P : G → ℂ} (hp : ∀ᵐ g ∂μ, P g = sectionPair χ f f' μ ν g) :
    Integrable (original χ f f' (fun e w ↦ B e w) u v) (μ.prod (ν.prod μ)) ∧
    Integrable (fun g ↦ B (u g) (v 1) * P g) μ ∧
    Integrable (fun x ↦ B (xi μ χ f u x) (xi μ χ f' v x)) ν ∧
    (∫ g, B (u g) (v 1) * P g ∂μ) = ∫ x, B (xi μ χ f u x) (xi μ χ f' v x) ∂ν := by
  have hk := paired_integrable B hm hu hv
  exact ⟨original_integrable _ _ _ _ _ _ hχ hi hk,
    weak_pairing _ _ _ _ _ _ hχ hi hk (xi_weak B hu.integrable)
      (xi_weak B.flip hv.integrable) hp⟩

end BMSZ.Analysis.OpenCell
