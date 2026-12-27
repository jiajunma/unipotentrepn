import CombUnipotent.Analysis.HeisenbergFailure

/-! # Exact quotient exponents at the doubling endpoint from frame data -/

noncomputable section
namespace BMSZ.Analysis.QuaternionicBoundary
open Heisenberg MeasureTheory Real Positive.Rallis

variable {G H K : Type*} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
  {dg : Measure G} {dh : Measure H} [SFinite dg] [SFinite dh] {C B : ℝ}
  (T : Cartan (n := 1) dg (middle.jacobian C))
  (U : Cartan (n := 1) dh (outside.jacobian B))
  (hC : 0 < C) (hB : 0 < B) (hT : Measurable T.coord) (hU : Measurable U.coord)
  [CompactSpace K] {Ξ Ξ' : Coord 1 → ℝ} (hc : HC (2/2) 4 3 Ξ) (hc' : HC (2/2) 4 1 Ξ')

include hC hB hT hU hc hc'

omit [BorelSpace G] in
theorem direct_exponent {W : Oscillator (G × H) 8}
    (he : T.coord 1 = 0)
    (D : Oscillator.CartanFrames K W 2 0 0 (T.coord ∘ Prod.fst) (U.coord ∘ Prod.snd))
    (S : W.Balanced) :
    ∃ (p q : Seminorm ℂ (CompletedTensor ℂ (Model 8))) (c : ℝ)
      (I : MatrixIntegral dh trivialCoeff (fun h ↦ W.coeff (1,h)) p q c), 0 < c ∧
      IsGreatest {η : ℝ | Nonempty (ReducedBound I.form
        (fun g ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ ℂ) (W.move.left g))
        T.coord 2 η Ξ)} (-1) := by
  refine forward_sharp (J := K) T U hC hB hT hU hc hc' he W.move ?_ ?_
    (Vacuum.vector 8) (Vacuum.vector 8) S.spherical D.value
  · convert D.chart using 1
  · exact fun u v ↦ ((W.coeff_continuous u v).comp
      (continuous_const.prodMk continuous_id)).measurable

omit [BorelSpace H] [Group H] [TopologicalSpace H] in
theorem reverse_exponent {D : Type*} [Group D] [TopologicalSpace D]
    {W : Oscillator (D × G) 16} (R : D → Coord 2) (he : R 1 = 0)
    {Ξ₀ : Coord 2 → ℝ} (hc₀ : HC (2/2) 4 5 Ξ₀)
    (ι : H → D) (hr : ∀ y, R (ι y) = pad 1 (U.coord y))
    (P : Oscillator.CartanFrames K W 2 0 0 (R ∘ Prod.fst) (T.coord ∘ Prod.snd))
    (S : W.Balanced) :
    ∃ (p q : Seminorm ℂ (CompletedTensor ℂ (Model 16))) (c : ℝ)
      (I : MatrixIntegral dg trivialCoeff (fun g ↦ W.coeff (1,g)) p q c), 0 < c ∧
      let X := {η : ℝ | Nonempty (ReducedBound I.form
        (fun d ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ ℂ) (W.move.left d)) R 2 η Ξ₀)}
      IsGreatest X (-3) ∧ ¬ ∃ (μ η a : ℝ) (L : Coord 1 → ℝ), -4 < μ + η ∧ 0 ≤ a ∧
        IsBounded 2 μ Ξ' L ∧ (∀ y, 1 ≤ a * L (U.coord y)) ∧ η ∈ X := by
  refine opposite_sharp_value (J := K) T U hC hB hT hU hc hc' R he hc₀ ι hr W.move ?_ ?_
    (Vacuum.vector 16) (Vacuum.vector 16) ?_
  · convert P.chart using 1
  · exact fun u v ↦ ((W.coeff_continuous u v).comp
      (continuous_const.prodMk continuous_id)).measurable
  · rintro ⟨g,y⟩
    have h := P.positive S (ι y,g)
    simp only [Function.comp_apply,hr] at h
    obtain ⟨w,w',hw,hw',heq⟩ := Vacuum.factors (T.coord g) (U.coord y)
    exact ⟨w,w',hw,hw',h.trans heq⟩

end BMSZ.Analysis.QuaternionicBoundary
