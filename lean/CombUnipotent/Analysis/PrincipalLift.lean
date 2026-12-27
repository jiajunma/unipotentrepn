import CombUnipotent.Analysis.PrincipalWall

/-!
# The growth obstruction on the actual radical quotient

We test only the translates along one wall. The first matrix integral is
the ordinary lift. Its action and the two vectors need no injectivity
or nonvanishing hypotheses.
-/

noncomputable section
namespace BMSZ.Analysis.Principal
open MeasureTheory Real

variable {G H K : Type*} [MeasurableSpace H] [MeasurableSpace K]
  {dh : Measure H} {dk : Measure K} [IsProbabilityMeasure dk] {B : ℝ}
  (P : Projection dk) (S : Cartan (n := 1) dh (source.jacobian B))

theorem lower_complex (hB : 0 < B) (hS : Measurable S.coord)
    {t : ℝ} (ht : 1 ≤ t) (f : H → ℂ) (hi : Integrable f dh)
    (hf : ∀ y, f y = ((P.phi (S.coord y) *
      Vacuum.coefficient 2 0 2 (wall t) (S.coord y) : ℝ) : ℂ)) :
    B/4^5 * exp (-11) * exp (-5*t) ≤ ‖∫ y, f y ∂dh‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  refine le_trans ?_ (le_of_eq (integral_re hi))
  exact wall_lower P S hB hS ht (fun y ↦ (f y).re) hi.re (fun y ↦ by rw [hf,Complex.ofReal_re])

variable {E F U V : Type*}
  [AddCommGroup E] [AddCommGroup F] [AddCommGroup U] [AddCommGroup V]
  [Module ℂ E] [Module ℂ F] [Module ℂ U] [Module ℂ V]
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
  {A : H → Pairing E U} {W : H → Pairing F V}
  {p : Seminorm ℂ (CompletedTensor E F)} {q : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ} (I : MatrixIntegral dh A W p q C)
  (x : E) (u : U) (y : F) (v : V)
  (hx : ∀ h, A h x u = (P.phi (S.coord h) : ℂ))

include hx in
theorem quotient_lower (hB : 0 < B) (hS : Measurable S.coord)
    {t : ℝ} (ht : 1 ≤ t) (L : F →L[ℂ] F)
    (hy : ∀ h, Vacuum.CartanValue 2 0 2 (wall t) (S.coord h) 1 (W h (L y) v)) :
    B/4^5 * exp (-11) * exp (-5*t) ≤
      ‖Pairing.reduce I.form (I.form.ker.mkQ (pureTensor x (L y)))
        (I.form.flip.ker.mkQ (pureTensor u v))‖ := by
  rw [Pairing.reduce_mk, I.formula]
  have hi := I.absolute (pureTensor x (L y)) (pureTensor u v)
  simp only [I.pure] at hi
  refine lower_complex P S hB hS ht _ hi (fun h ↦ ?_)
  rw [hx,(hy h).eval,one_mul,Complex.ofReal_mul]

include hx in
/-- The sentence preceding (10.4) would require η > -2. The first quotient
has a coefficient for which no such growth majorant is possible. -/
theorem no_overconvergence (hB : 0 < B) (hS : Measurable S.coord)
    {Ξ : Coord 2 → ℝ} (hc : HC (2/2) 4 7 Ξ)
    (T : G → Coord 2) (σ : G → F →L[ℂ] F)
    (ha : ∀ t : ℝ, 1 ≤ t → ∃ g, T g = wall t ∧ ∀ h,
      Vacuum.CartanValue 2 0 2 (wall t) (S.coord h) 1 (W h (σ g y) v)) :
    ¬ ∃ η, -2 < η ∧ Nonempty (ReducedBound I.form
      (fun g ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (σ g)) T 2 η Ξ) := by
  rintro ⟨η,hη,⟨L⟩⟩
  let a := I.form.ker.mkQ (pureTensor x y)
  let b := I.form.flip.ker.mkQ (pureTensor u v)
  apply wall_growth hc hη L.growth (d := B/4^5 * exp (-11)) (by positivity)
    (mul_nonneg (apply_nonneg L.P a) (apply_nonneg L.Q b))
  intro t ht
  obtain ⟨g,hg,hy⟩ := ha t ht
  have h := L.estimate g a b
  dsimp only [a,b] at h
  rw [L.act_mk,CompletedTensor.map_pure,ContinuousLinearMap.id_apply,hg] at h
  exact (quotient_lower P S I x u y v hx hB hS ht (σ g) hy).trans h

end BMSZ.Analysis.Principal
