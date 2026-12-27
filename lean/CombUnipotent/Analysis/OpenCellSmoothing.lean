import CombUnipotent.Analysis.OpenCellResult

/-!
# Construction, Lemma 7.8

Dixmier–Malliavin factorization is supplied as a finite sum of weak
convolutions. The smoothing input is the representability of the convolution
of an arbitrary continuous functional on the contragredient by one test
function. Neither hypothesis refers to surjectivity of the map in the lemma.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory

variable {H U A D : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  [OpensMeasurableSpace H] {μ : Measure H} [IsFiniteMeasureOnCompacts μ]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
  [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]

omit [Group H] in
theorem compact_product {f z : H → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hz : Continuous z) : Integrable (fun h ↦ f h * z h) μ :=
  (hf.mul hz).integrable_of_hasCompactSupport hc.mul_right

/-- Weak form of the factorization input for the larger representation. -/
def Factorization (μ : Measure H) (test : Set (H → ℂ)) (act : H → U → U) : Prop :=
  ∀ u : U, ∃ (n : ℕ) (f : Fin n → H → ℂ) (v : Fin n → U),
    (∀ i, f i ∈ test) ∧ ∀ L : U →L[ℂ] ℂ,
      L u = ∑ i, ∫ h, f i h * L (act h (v i)) ∂μ

/-- The smoothing theorem used for one test function and one arbitrary
continuous functional on the contragredient. -/
def Smoothing (μ : Measure H) (test : Set (H → ℂ)) (dual : H → D → D)
    (b : A →ₗ[ℂ] D →ₗ[ℂ] ℂ) : Prop :=
  ∀ f ∈ test, ∀ L : D →L[ℂ] ℂ, ∃ a, ∀ d,
    b a d = ∫ h, f h * L (dual h⁻¹ d) ∂μ

variable {test : Set (H → ℂ)} {act : H → U → U} {dual : H → D → D}
  {b : A →ₗ[ℂ] D →ₗ[ℂ] ℂ} {P : U →ₗ[ℂ] D →ₗ[ℂ] ℂ} {φ : A →L[ℂ] U}

omit [TopologicalSpace A] in
/-- Invariance moves the action to the inverse on the contragredient. -/
theorem convolution (ht : ∀ f ∈ test, Continuous f ∧ HasCompactSupport f)
    (hs : Smoothing μ test dual b) (ha : ∀ u, Continuous (fun h ↦ act h u))
    (hc : Continuous (fun q : U × D ↦ P q.1 q.2))
    (hi : ∀ h u d, P (act h u) d = P u (dual h⁻¹ d))
    {f} (hf : f ∈ test) (u : U) :
    ∃ a, ∀ d, Integrable (fun h ↦ f h * P (act h u) d) μ ∧
      b a d = ∫ h, f h * P (act h u) d ∂μ := by
  let L : D →L[ℂ] ℂ := ⟨P u,hc.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨a,he⟩ := hs f hf L
  refine ⟨a,fun d ↦ ⟨?_,?_⟩⟩
  · exact compact_product (ht _ hf).1 (ht _ hf).2
      (hc.comp ((ha u).prodMk continuous_const))
  · simp_rw [hi]
    exact he d

/-- Weak convolutions give representatives in the smaller space term by term.
The finite sum represents the original vector by nondegeneracy. -/
theorem surjective_of_smoothing (ht : ∀ f ∈ test, Continuous f ∧ HasCompactSupport f)
    (hdm : Factorization μ test act) (hs : Smoothing μ test dual b)
    (ha : ∀ u, Continuous (fun h ↦ act h u))
    (hc : Continuous (fun q : U × D ↦ P q.1 q.2))
    (hi : ∀ h u d, P (act h u) d = P u (dual h⁻¹ d))
    (he : ∀ a d, P (φ a) d = b a d) (hn : ∀ u, (∀ d, P u d = 0) → u = 0) :
    Function.Surjective φ := by
  intro u
  obtain ⟨n,f,v,hf,hu⟩ := hdm u
  choose w hw using fun i ↦ convolution ht hs ha hc hi (hf i) (v i)
  refine ⟨∑ i, w i,sub_eq_zero.mp (hn _ ?_)⟩
  intro d
  let L : U →L[ℂ] ℂ := ⟨P.flip d,hc.comp (continuous_id.prodMk continuous_const)⟩
  rw [map_sub,LinearMap.sub_apply,he,sub_eq_zero]
  change b.flip d (∑ i, w i) = L u
  rw [map_sum,hu]
  exact Finset.sum_congr rfl fun i _ ↦ (hw i d).2

/-- The open mapping theorem enters only as an implication for surjections. -/
theorem smoothing_equiv (ht : ∀ f ∈ test, Continuous f ∧ HasCompactSupport f)
    (hdm : Factorization μ test act) (hs : Smoothing μ test dual b)
    (ha : ∀ u, Continuous (fun h ↦ act h u))
    (hc : Continuous (fun q : U × D ↦ P q.1 q.2))
    (hi : ∀ h u d, P (act h u) d = P u (dual h⁻¹ d))
    (he : ∀ a d, P (φ a) d = b a d) (hn : ∀ u, (∀ d, P u d = 0) → u = 0)
    (hj : Function.Injective φ) (ho : Function.Surjective φ → IsOpenMap φ) :
    ∃ e : A ≃L[ℂ] U, ∀ a, e a = φ a := by
  have h := surjective_of_smoothing ht hdm hs ha hc hi he hn
  let e := LinearEquiv.ofBijective φ.toLinearMap ⟨hj,h⟩
  have he' : Continuous e.symm := by
    apply ((ho h).isQuotientMap φ.continuous h).continuous_iff.mpr
    have hx : e.symm ∘ φ = id := funext fun x ↦ e.symm_apply_apply x
    rw [hx]
    exact continuous_id
  exact ⟨⟨e,φ.continuous,he'⟩,fun _ ↦ rfl⟩

end BMSZ.Analysis.OpenCell
