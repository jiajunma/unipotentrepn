import CombUnipotent.Analysis.OpenCellFrechetBilinear

/-!
# Open-cell pairing with constructed Fréchet averages

This builds both averages and the scalar majorants required by the
pure-tensor quotient theorem. Neither weak integral is an input.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Frechet
open MeasureTheory MeasureTheory.Measure

variable {G X E F : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  {χ : G →* ℂ} {f f' : G → X → ℂ} {u : G → E} {v : G → F}
  {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}

omit [MeasurableSpace G] [UniformSpace E] [UniformSpace F] in
theorem paired_eq (χ : G →* ℂ) (f f' : G → X → ℂ) (u : G → E) (v : G → F)
    (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (z : X × G × G) :
    paired χ f f' (fun x y ↦ B x y) u v z =
      B (weighted χ f u z.1 z.2.1) (weighted χ f' v z.1 z.2.2) := by
  rw [paired,weighted,weighted,map_smul B,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul]

variable [IsUniformAddGroup E] [PolynormableSpace ℂ E] [CompleteSpace E] [SigmaFinite μ]

theorem Dominated.weak (h : Dominated μ (weighted χ f u))
    (hB : Continuous (fun z : E × F ↦ B z.1 z.2)) :
    WeakAverage μ (fun x y ↦ B x y) (scalar χ f) u h.average := by
  intro x y
  let L : E →L[ℂ] ℂ := ⟨B.flip y,hB.comp (continuous_id.prodMk continuous_const)⟩
  have he (g : G) : L (weighted χ f u x g) = scalar χ f x g * B (u g) y := by
    rw [weighted,map_smul]
    rfl
  have hl := (h.summable x).represents L
  simp_rw [he] at hl
  exact hl

variable [IsUniformAddGroup F] [PolynormableSpace ℂ F] [CompleteSpace F]
  [MeasurableSpace X] {ν : Measure X}

/-- Pure data for the open-cell quotient. The only geometric pairing formula
assumed here is the disintegration of the original section coefficient. -/
def toPure (hχ : ∀ g, χ g * χ g = 1)
    (hB : Continuous (fun z : E × F ↦ B z.1 z.2))
    (hi : ∀ h g, B (u (h * g)) (v h) = B (u g) (v 1))
    (hm : AEStronglyMeasurable (paired χ f f' (fun x y ↦ B x y) u v) (ν.prod (μ.prod μ)))
    (hl : Dominated μ (weighted χ f u)) (hr : Dominated μ (weighted χ f' v))
    {P : G → ℂ} (hp : ∀ᵐ g ∂μ, P g = sectionPair χ f f' μ ν g) :
    Pure μ ν χ (fun x y ↦ B x y) := by
  let h := pairing_seminorms hB
  let p := h.choose
  let q := h.choose_spec.choose
  let hs := h.choose_spec.choose_spec
  let ha := hl.bound p hs.1
  let hb := hr.bound q hs.2.1
  exact {
    f := f, f' := f', u := u, v := v, inv := hi, sectionCoeff := P, cell := hp
    left := hl.average, right := hr.average
    hleft := hl.weak hB
    hright := hr.weak (B := B.flip) (hB.comp continuous_swap)
    hm := hm, e := fun g ↦ p (u g), e' := fun g ↦ q (v g)
    growth := fun g k ↦ hs.2.2 _ _
    a := ha.choose, b := hb.choose, ha := ha.choose_spec.1, hb := hb.choose_spec.1
    bound := fun x g ↦ (seminorm_weighted hχ p x g).symm.trans_le (ha.choose_spec.2 x g)
    bound' := fun x g ↦ (seminorm_weighted hχ q x g).symm.trans_le (hb.choose_spec.2 x g)
    nonneg := fun g ↦ apply_nonneg p _
    nonneg' := fun g ↦ apply_nonneg q _ }

variable [MeasurableMul₂ G] [MeasurableInv G] [IsFiniteMeasure ν]
  [IsMulLeftInvariant μ] [IsInvInvariant μ]

/-- Construction, Lemma 7.6, for a pair of pure sections. -/
theorem xi_pairing (hχ : ∀ g, χ g * χ g = 1)
    (hB : Continuous (fun z : E × F ↦ B z.1 z.2))
    (hi : ∀ h g, B (u (h * g)) (v h) = B (u g) (v 1))
    (hm : AEStronglyMeasurable (paired χ f f' (fun x y ↦ B x y) u v) (ν.prod (μ.prod μ)))
    (hl : Dominated μ (weighted χ f u)) (hr : Dominated μ (weighted χ f' v))
    {P : G → ℂ} (hp : ∀ᵐ g ∂μ, P g = sectionPair χ f f' μ ν g) :
    Integrable (original χ f f' (fun x y ↦ B x y) u v) (μ.prod (ν.prod μ)) ∧
    Integrable (fun g ↦ B (u g) (v 1) * P g) μ ∧
    Integrable (fun x ↦ B (hl.average x) (hr.average x)) ν ∧
    (∫ g, B (u g) (v 1) * P g ∂μ) = ∫ x, B (hl.average x) (hr.average x) ∂ν :=
  (toPure hχ hB hi hm hl hr hp).integrals hχ

end BMSZ.Analysis.OpenCell.Frechet
