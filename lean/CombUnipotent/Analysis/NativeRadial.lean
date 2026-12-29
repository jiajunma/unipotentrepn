import CombUnipotent.Analysis.IntegralFockDoubleGroup
import CombUnipotent.Analysis.RadialPolynomialIntegral

/-!
# The radial assertions of JAMS Section 6 on the classical groups

The coordinate map comes from the defining representation, including on a cover.
The spherical function is the normalized Iwasawa integral. We allow any Haar
normalization, independently of the measure chosen in the group record.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open MeasureTheory BMSZ.Analysis.Positive RootDensity RadialPolynomial

/-- A choice of matrix group or genuine double cover for *every* valid signature. -/
def standardGroup (s : Signature) : ClassicalGroup := (standard_exists s).choose

@[simp] theorem standardGroup_sig (s : Signature) : (standardGroup s).sig = s :=
  (standard_exists s).choose_spec.1

theorem standardGroup_cover (s : Signature) : (standardGroup s).CoverData :=
  (standard_exists s).choose_spec.2.1

variable (S : ClassicalGroup)

/-- The function on page 34, read off from the polar coordinates of the projection. -/
def polarPsi (g : S.G) := psi S.sig.kind.mult (S.native.coord g)

theorem polarPsi_eigenvalues (g : S.G)
    (F : Symplectic.Factor (S.native.defining.data.rep g) S.sig.copies S.sig.zeroWeights
      (S.native.coord g)) : S.polarPsi g = Weights.eigenPsi F.diag.d := by
  rw [polarPsi, F.spec.psi_eq, S.sig.copies_eq]

theorem polarPsi_compact (k l : S.native.K) (g : S.G) :
    S.polarPsi (k * g * l) = S.polarPsi g := by
  rw [polarPsi, S.native.compact_coord, polarPsi]

/-- All lifts of a fixed Cartan representative belong to the same compact double
coset. Absorb the error in the projection into the right compact factor. -/
theorem compact_factors (g x : S.G)
    (hx : S.native.cover.proj x = S.native.model.torus (S.native.coord g)) :
    ∃ k l : S.native.K, g = (k : S.G) * x * l := by
  obtain ⟨_, k, l, h⟩ := S.native.model.factors (S.native.cover.proj g)
  obtain ⟨u, hu⟩ := S.native.cover.compact_onto S.matrix.compact k
  have he : S.native.cover.proj u = (k : S.H) := congrArg Subtype.val hu
  have hl : S.native.cover.proj (((u : S.G) * x)⁻¹ * g) = (l : S.H) := by
    rw [map_mul, map_inv, map_mul, he, hx]
    exact inv_mul_eq_iff_eq_mul.mpr h
  exact ⟨u, ⟨_, show S.native.cover.proj (((u : S.G) * x)⁻¹ * g) ∈ S.matrix.compact by
    rw [hl]; exact l.property⟩, (mul_inv_cancel_left _ _).symm⟩

/-- The radial hypothesis in the polynomial estimate is exactly bi-invariance. -/
theorem radial_iff (f : S.G → ℝ) :
    Radial S.native.coord f ↔ ∀ (k l : S.native.K) (g : S.G), f (k * g * l) = f g := by
  refine ⟨fun h k l g ↦ h _ _ (S.native.compact_coord k l g), ?_⟩
  intro h g g' he
  obtain ⟨x, hx⟩ := S.native.cover.onto (S.native.model.torus (S.native.coord g))
  obtain ⟨k, l, hk⟩ := S.compact_factors g x hx
  obtain ⟨u, v, hu⟩ := S.compact_factors g' x (he ▸ hx)
  rw [hk, hu, h, h]

/-- JAMS Lemma 6.3, including negative parameters at real rank zero. -/
theorem lemma_6_3 :
    ∃ C : ℝ, 0 < C ∧ ∀ g : S.G,
      S.polarPsi g ^ S.sig.kind.nu S.sig.dim ≤ C * S.native.spherical g := by
  obtain ⟨C, hC, h⟩ := RadialPolynomial.lemma_6_3 (Data.mult_pos _).le
    S.sig.kind.beta_pos.le S.native.hc
  exact ⟨C, hC, fun g ↦ S.native.identify g ▸ h (S.native.coord g)⟩

/-- JAMS Lemma 6.4 for every bi-invariant polynomial weight and every positive
exponent. Signed polynomials are allowed. -/
theorem lemma_6_4 (dg : Measure S.G) [dg.IsHaarMeasure] (f : S.G → ℝ)
    (hk : ∀ (k l : S.native.K) (g : S.G), f (k * g * l) = f g)
    (hp : PolynomialOn S.native.geometry f) {ν : ℝ} (hν : 0 < ν) :
    Integrable (fun g ↦ f g * S.polarPsi g ^ ν * S.native.spherical g ^ 2) dg := by
  have := S.native.compact
  let T := S.native.haar dg
  have hm : Measurable (fun g ↦ S.native.profile (S.native.coord g)) := by
    simp only [S.native.identify]
    exact S.native.formula.cont.measurable
  have hi := RadialPolynomial.lemma_6_4 T.cartan (S.sig.restrictedDensity T.subset T.pos)
    S.native.hc (Data.mult_pos _) hν S.continuous.measurable hm ((S.radial_iff f).mpr hk) hp
  change Integrable (fun g ↦ f g * S.polarPsi g ^ ν * S.native.profile (S.native.coord g) ^ 2)
    dg at hi
  simpa only [S.native.identify] using hi

variable {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

/-- Lemma 6.16 with the compact subgroup, Haar measure and spherical function of
this group. Neither a coefficient exponent nor a positivity input is required. -/
theorem lemma_6_16 (dg : Measure S.G) [dg.IsHaarMeasure]
    {π : Action S.G P} {τ : Action S.G Q}
    (hπ : ∀ z, Continuous fun g ↦ π g z) (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (hw : WeakRegular dg τ) {r : ℕ} (u : Fin r → P) (v : Fin r → Q)
    (hk : ∀ i, KFinite S.native.K τ (v i))
    (hi : ∀ i j, Integrable (fun g ↦ coeff π (u i) (u j) g * (S.native.spherical g : ℂ)) dg) :
    Integrable (gram π τ u v) dg ∧ Nonnegative (∫ g, gram π τ u v g ∂dg) := by
  have := S.native.compact
  have := S.native.localG
  have := S.native.inv dg
  exact S.native.formula.hls hπ hτ hw r u v hk hi

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
