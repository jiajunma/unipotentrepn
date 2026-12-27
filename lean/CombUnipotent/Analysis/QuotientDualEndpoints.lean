import CombUnipotent.Analysis.QuotientDualTarget
import CombUnipotent.Analysis.PrincipalEndpoint

/-! # The three sharp endpoints with the original growth predicate -/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory Real QuotientDual

namespace QuotientDual

/-- Definition 7.2. The second growth estimate is on the ambient group. -/
def ConvergentPair {H G E U F V α β : Type*} {n m : ℕ}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {t : H → Coord n} {r : G → Coord m}
    (d : RadialPolynomial.Geometry t α) (d' : RadialPolynomial.Geometry r β)
    (c N : ℝ) (Ξ : Coord n → ℝ) (Ξ' : Coord m → ℝ)
    (act : H → E →L[ℂ] E) (A : Pairing E U) (σ : G → F →L[ℂ] F) (B : Pairing F V) : Prop :=
  ∃ μ η, -N < μ + η ∧ Bounded d c μ Ξ act A ∧ Bounded d' c η Ξ' σ B

end QuotientDual

variable {G H J E F U V : Type*} [Group G] [Group H]
  [TopologicalSpace J] [CompactSpace J]
  [AddCommGroup E] [AddCommGroup F] [AddCommGroup U] [AddCommGroup V]
  [Module ℂ E] [Module ℂ F] [Module ℂ U] [Module ℂ V]
  [TopologicalSpace E] [TopologicalSpace F] [IsTopologicalAddGroup F] [TopologicalSpace U] [TopologicalSpace V]
  [Module ℝ F] [Module ℝ V] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [ContinuousSMul ℂ F] [ContinuousSMul ℂ V]

namespace Principal

variable {K : Type*} [MeasurableSpace H] [MeasurableSpace K]
  {dh : Measure H} {dk : Measure K} [IsProbabilityMeasure dk] {B : ℝ}
  (P : Projection dk) (S : Cartan (n := 1) dh (source.jacobian B))
  {A : H → Pairing E U} {W : G × H → Pairing F V}


theorem sharp_paper (hB : 0 < B) (hS : Measurable S.coord)
    (hm : Measurable (Function.uncurry P.height))
    (hs : HC (2/2) 4 3 P.xi) {Ξ : Coord 2 → ℝ} (hc : HC (2/2) 4 7 Ξ)
    {p₁ : Seminorm ℂ E} {q₁ : Seminorm ℂ U} (hp : Continuous p₁) (hq : Continuous q₁)
    (hA : ∀ h x u, ∃ f g : K → ℂ, (∀ k, ‖f k‖ ≤ p₁ x) ∧ (∀ k, ‖g k‖ ≤ q₁ u) ∧
      A h x u = ∫ k, (P.weight (S.coord h) k : ℂ) * f k * g k ∂dk)
    (ha : ∀ x u, Measurable fun h ↦ A h x u)
    (T : G → Coord 2) (he : T 1 = 0) (ht : ∀ t : ℝ, 1 ≤ t → ∃ g, T g = wall t)
    (M : Move W 1) (hM : M.Laws) {α : Type*} (d : RadialPolynomial.Geometry T α)
    (D : OscillatorChart J 24 W 2 8 6 (T ∘ Prod.fst) (S.coord ∘ Prod.snd))
    (hw : ∀ y v, Measurable fun h ↦ W (1,h) y v)
    (x : E) (u : U) (y : F) (v : V)
    (hx : ∀ h, A h x u = (P.phi (S.coord h) : ℂ))
    (hv : Vacuum.Spherical (fun a ↦ W a y v))
    (hW : ∀ a, ∃ ζ, ‖ζ‖ = 1 ∧ Vacuum.CartanValue 2 0 2
      (T a.1) (S.coord a.2) ζ (W a y v)) :
    ∃ (p : Seminorm ℂ (CompletedTensor E F)) (q : Seminorm ℂ (CompletedTensor U V)) (C : ℝ)
      (I : MatrixIntegral dh A (fun h ↦ W (1,h)) p q C), 0 < C ∧
      Sharp (M.target hM) I d 2 (-2) Ξ := by
  obtain ⟨p,q,C,I,hC,hI⟩ := sharp P S hB hS hm hs hc hp hq hA ha T he ht M D hw x u y v hx hv hW
  exact ⟨p,q,C,I,hC,(sharp_iff (M.target hM) I d hc.pos).mpr hI⟩

end Principal

namespace QuaternionicBoundary
open Positive.Rallis

variable {G H J F V : Type*} [Group G] [Group H] [MeasurableSpace G] [MeasurableSpace H]
  {dg : Measure G} {dh : Measure H} [SFinite dg] [SFinite dh]
  [TopologicalSpace J] [CompactSpace J]
  [AddCommGroup F] [AddCommGroup V] [Module ℂ F] [Module ℂ V]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [TopologicalSpace V]
  [Module ℝ F] [Module ℝ V] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [ContinuousSMul ℂ F] [ContinuousSMul ℂ V]
  {C B : ℝ} (T : Cartan (n := 1) dg (middle.jacobian C))
  (U : Cartan (n := 1) dh (outside.jacobian B))
  (hC : 0 < C) (hB : 0 < B) (hT : Measurable T.coord) (hU : Measurable U.coord)
  {Ξ Ξ' : Coord 1 → ℝ} (hc : HC (2/2) 4 3 Ξ) (hc' : HC (2/2) 4 1 Ξ')


include hC hB hT hU hc hc'

theorem forward_sharp_paper {W : G × H → Pairing F V} (he : T.coord 1 = 0)
    (M : Move W 1) (hM : M.Laws) {α : Type*} (d : RadialPolynomial.Geometry T.coord α)
    (D : OscillatorChart J 8 W 2 4 4 (T.coord ∘ Prod.fst) (U.coord ∘ Prod.snd))
    (hm : ∀ y v, Measurable fun h ↦ W (1,h) y v)
    (y : F) (v : V) (hv : Vacuum.Spherical (fun a ↦ W a y v))
    (hW : ∀ a, ∃ ζ, ‖ζ‖ = 1 ∧ Vacuum.CartanValue 2 0 0
      (T.coord a.1) (U.coord a.2) ζ (W a y v)) :
    ∃ (p : Seminorm ℂ (CompletedTensor ℂ F)) (q : Seminorm ℂ (CompletedTensor ℂ V)) (c : ℝ)
      (I : MatrixIntegral dh trivialCoeff (fun h ↦ W (1,h)) p q c), 0 < c ∧
      Sharp (M.target hM) I d 2 (-1) Ξ := by
  obtain ⟨p,q,c,I,hc₀,hI⟩ := forward_sharp T U hC hB hT hU hc hc' he M D hm y v hv hW
  exact ⟨p,q,c,I,hc₀,(sharp_iff (M.target hM) I d hc.pos).mpr hI⟩

omit [Group G] [Group H] in
theorem opposite_sharp_paper {D : Type*} [Group D] {W : D × G → Pairing F V}
    (R : D → Coord 2) (he : R 1 = 0) {Ξ₀ : Coord 2 → ℝ} (hc₀ : HC (2/2) 4 5 Ξ₀)
    (ι : H → D) (hr : ∀ y, R (ι y) = pad 1 (U.coord y))
    (M : Move W 1) (hM : M.Laws) {α β : Type*} (d : RadialPolynomial.Geometry R α)
    (d' : RadialPolynomial.Geometry U.coord β)
    (S : OscillatorChart J 16 W 2 8 4 (R ∘ Prod.fst) (T.coord ∘ Prod.snd))
    (hm : ∀ y v, Measurable fun g ↦ W (1,g) y v)
    (z : F) (v : V)
    (hW : ∀ a : G × H, ∃ w w' : ℂ,
      Vacuum.CartanValue 2 0 0 (T.coord a.1) (U.coord a.2) 1 w ∧
      Vacuum.CartanValue 2 0 0 (T.coord a.1) (0 : Coord 1) 1 w' ∧
      W (ι a.2,a.1) z v = w*w') :
    ∃ (p : Seminorm ℂ (CompletedTensor ℂ F)) (q : Seminorm ℂ (CompletedTensor ℂ V)) (c : ℝ)
      (I : MatrixIntegral dg trivialCoeff (fun g ↦ W (1,g)) p q c), 0 < c ∧
      Sharp (M.target hM) I d 2 (-3) Ξ₀ ∧
      ∀ {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
        (J' : Pairing (CompletedTensor ℂ F ⧸ I.form.ker) Y),
        IsGreatest {η : ℝ | Bounded d 2 η Ξ₀ ((M.target hM).onQuotient I) J'} (-3) →
          ¬ ConvergentPair d' d 2 4 Ξ' Ξ₀ (fun _ ↦ ContinuousLinearMap.id ℂ ℂ)
            (LinearMap.mul ℂ ℂ) ((M.target hM).onQuotient I) J' := by
  obtain ⟨p,q,c,I,hc₁,hI,hn⟩ :=
    opposite_sharp_value T U hC hB hT hU hc hc' R he hc₀ ι hr M S hm z v hW
  refine ⟨p,q,c,I,hc₁,(sharp_iff (M.target hM) I d hc₀.pos).mpr hI,?_⟩
  intro Y _ _ _ J' hJ
  rintro ⟨μ,η,ht,hμ,hη⟩
  obtain ⟨L,p',q',_,hL,_,_,hb⟩ := hμ.control hc'.pos
  refine hn ⟨μ,-3,p' 1 * q' 1,L,ht.trans_le (add_le_add le_rfl (hJ.2 hη)),
    mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _),hL,fun y ↦ ?_,hI.1⟩
  simpa using hb y 1 1

end QuaternionicBoundary
end BMSZ.Analysis
