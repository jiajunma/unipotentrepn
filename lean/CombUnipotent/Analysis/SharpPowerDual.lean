import CombUnipotent.Analysis.SharpPower

/-! # Dual parameters and the invariant bilinear compact pairing -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open BMSZ.Analysis.Positive Principal.Model
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  (D : Iwasawa dk) (s : ℝ)

variable [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure dk]

omit [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure dk] in
theorem product (g : G) (f h : C(K,ℂ)) (k : K) :
    transform D s g f k * transform D (2-s) g h k =
    D.j (k*g)^2 • (f (D.κ (k*g)) * h (D.κ (k*g))) := by
  rw [transform_apply,transform_apply,mul_mul_mul_comm,← Complex.ofReal_mul,
    complementary,Complex.real_smul]

theorem invariant_real (g : G) (f h : C(K,ℂ)) (L : ℂ →L[ℝ] ℝ) :
    L (Frame.pair dk (transform D s g f) (transform D (2-s) g h)) =
      L (Frame.pair dk f h) := by
  rw [Frame.pair_apply,Frame.pair_apply,
    ← L.integral_comp_comm (Frame.integrable_prod dk _ _),
    ← L.integral_comp_comm (Frame.integrable_prod dk _ _)]
  simp_rw [product,map_smul,smul_eq_mul]
  exact D.jac g (fun k ↦ L (f k * h k)) (L.continuous.comp (f.continuous.mul h.continuous))

theorem invariant (g : G) (f h : C(K,ℂ)) :
    Frame.pair dk (transform D s g f) (transform D (2-s) g h) = Frame.pair dk f h :=
  Complex.ext (invariant_real D s g f h Complex.reCLM) (invariant_real D s g f h Complex.imCLM)

theorem paired [dk.IsOpenPosMeasure] :
    QuotientDual.Paired (action D s) (action D (2-s)) (Frame.pair dk) := by
  refine ⟨Frame.pair_continuous dk,?_,?_,?_⟩
  · intro x hx
    by_contra h
    have h₁ := Frame.detects dk x h
    rw [hx] at h₁
    exact lt_irrefl _ h₁
  · intro x hx
    by_contra h
    have h₁ := Frame.detects dk x h
    have he : Frame.pair dk x (star x) = Frame.pair dk (star x) x :=
      integral_congr_ae (Filter.Eventually.of_forall fun k ↦ mul_comm _ _)
    rw [he,hx] at h₁
    exact lt_irrefl _ h₁
  · intro g x y
    have he := invariant D s g (transform D s g⁻¹ x) y
    rw [← transform_mul,mul_inv_cancel,transform_one] at he
    exact he

end BMSZ.Analysis.Sharp
