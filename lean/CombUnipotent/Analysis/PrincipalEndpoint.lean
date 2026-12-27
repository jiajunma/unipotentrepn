import CombUnipotent.Analysis.PrincipalConclusion
import CombUnipotent.Analysis.PositiveRealTrivial

/-!
# Both reduced lifts at the quaternionic endpoint

The trivial representations are realized by the scalar field. The two
matrix integrals are constructed using the oscillator charts. In each
order the corrected exponent is the greatest possible one.
-/

noncomputable section
namespace BMSZ.Analysis.QuaternionicBoundary
open MeasureTheory Real Positive.Rallis

def doubled : RootDensity.Signature := ⟨.Dstar,4,4,by simp [RootDensity.Valid]⟩
def zero : RootDensity.Signature := ⟨.Dstar,0,0,by simp [RootDensity.Valid]⟩

/-- The example belongs to (7.20) with k = 4 and κ = 0, including
the weaker hypothesis of Lemma 7.11. -/
theorem split_parameters :
    let N := (middle.dim : ℝ)
    let N' := (outside.dim : ℝ)
    let ν := middle.kind.nu N
    let ν' := outside.kind.nu N'
    let κ := (zero.dim : ℝ)/2
    let μ := -ν'
    doubled.p = outside.q + outside.p ∧ doubled.q = outside.p + outside.q ∧
    doubled.p = middle.dim ∧ doubled.q = middle.dim ∧
    N = 4 ∧ N' = 4 ∧ middle.kind.doubled N = doubled.dim ∧ κ = 0 ∧ μ = -1 ∧
    -κ-3 < μ ∧ ¬ -κ-1 < μ ∧ ν' + outside.kind.extra - N < μ ∧
    ν - N' = -1 ∧ ν + middle.kind.extra - N' = 0 ∧
    doubled.kind.nu doubled.dim = 5 := by
  norm_num [doubled,middle,outside,zero,RootDensity.Signature.dim,Kind.nu,Kind.doubled,Kind.extra]

variable {G H J F V : Type*} [Group G] [Group H] [MeasurableSpace G] [MeasurableSpace H]
  {dg : Measure G} {dh : Measure H} [SFinite dg] [SFinite dh]
  [TopologicalSpace J] [CompactSpace J]
  [AddCommGroup F] [AddCommGroup V] [Module ℂ F] [Module ℂ V]
  [TopologicalSpace F] [TopologicalSpace V]
  [Module ℝ F] [Module ℝ V] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [ContinuousSMul ℂ F] [ContinuousSMul ℂ V]
  {C B : ℝ} (T : Cartan (n := 1) dg (middle.jacobian C))
  (U : Cartan (n := 1) dh (outside.jacobian B))
  (hC : 0 < C) (hB : 0 < B) (hT : Measurable T.coord) (hU : Measurable U.coord)
  {Ξ Ξ' : Coord 1 → ℝ} (hc : HC (2/2) 4 3 Ξ) (hc' : HC (2/2) 4 1 Ξ')

private def unitControl {X : Type*} [MeasurableSpace X] :
    Controlled (trivialCoeff (G := X)) (fun _ ↦ 1) :=
  ⟨_,_,continuous_norm,continuous_norm,fun _ ↦ zero_le_one,trivial_bound,
    fun _ _ ↦ measurable_const⟩

include hC hB hT hU hc hc'

/-- The second bullet of Proposition 7.4 fails. The first quotient has
greatest growth exponent -1 instead of the exponent 1 in Proposition 6.12. -/
theorem forward_sharp {W : G × H → Pairing F V} (he : T.coord 1 = 0)
    (M : Move W 1)
    (D : OscillatorChart J 8 W 2 4 4 (T.coord ∘ Prod.fst) (U.coord ∘ Prod.snd))
    (hm : ∀ y v, Measurable fun h ↦ W (1,h) y v)
    (y : F) (v : V) (hv : Vacuum.Spherical (fun a ↦ W a y v))
    (hW : ∀ a, ∃ ζ, ‖ζ‖ = 1 ∧ Vacuum.CartanValue 2 0 0
      (T.coord a.1) (U.coord a.2) ζ (W a y v)) :
    ∃ (p : Seminorm ℂ (CompletedTensor ℂ F)) (q : Seminorm ℂ (CompletedTensor ℂ V)) (c : ℝ)
      (I : MatrixIntegral dh trivialCoeff (fun h ↦ W (1,h)) p q c), 0 < c ∧
      IsGreatest {η : ℝ | Nonempty (ReducedBound I.form
        (fun g ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ ℂ) (M.left g)) T.coord 2 η Ξ)}
        (-1) := by
  let X : Input 2 4 1 (-1) Ξ' (outside.jacobian B) (fun _ ↦ 1) :=
    ⟨by norm_num,hc',outside_density hB,fun _ ↦ zero_le_one,trivial_input hc'⟩
  have h4 : (2:ℝ)^2 = 4 := by norm_num
  obtain ⟨p,q,c,I,hc₀,hI⟩ := OscillatorChart.first_lift (c := 2) (ν' := 1) (μ := -1)
    (ν := 3) (Ξ' := Ξ') (Ξ := Ξ) (W := fun _ ↦ 1) (by rw [h4]; exact X)
    (by rw [h4]; exact hc) U measurable_const (by norm_num) unitControl M D he hm
  refine ⟨p,q,c,I,hc₀,?_,?_⟩
  · rw [show (4:ℝ)-3-loss (2*2) (-1+4-1) = -1 by norm_num [loss]] at hI
    exact hI
  · intro η hη
    by_contra! hgt
    refine Vacuum.no_second_bound T U I 1 1 y v (fun _ ↦ by simp [trivialCoeff])
      hC hB hT hU hc M.left (fun _ ↦ 1) (fun _ ↦ norm_one) ?_ ⟨η,hgt,hη⟩
    intro g h
    rw [← M.first]
    exact hv.cartanValue (t := fun a ↦ T.coord a.1) (r := fun a ↦ U.coord a.2) hW (g,h)


omit [Group G] [Group H] in
/-- It suffices to compute the one restricted vacuum coefficient.
This variant allows direct calculation with the doubled symplectic
spectrum without a tensor product theorem for oscillator lifts. -/
theorem opposite_sharp_value {D : Type*} [Group D] {W : D × G → Pairing F V}
    (R : D → Coord 2) (he : R 1 = 0) {Ξ₀ : Coord 2 → ℝ} (hc₀ : HC (2/2) 4 5 Ξ₀)
    (ι : H → D) (hr : ∀ y, R (ι y) = pad 1 (U.coord y))
    (M : Move W 1)
    (S : OscillatorChart J 16 W 2 8 4 (R ∘ Prod.fst) (T.coord ∘ Prod.snd))
    (hm : ∀ y v, Measurable fun g ↦ W (1,g) y v)
    (z : F) (v : V)
    (hW : ∀ a : G × H, ∃ w w' : ℂ,
      Vacuum.CartanValue 2 0 0 (T.coord a.1) (U.coord a.2) 1 w ∧
      Vacuum.CartanValue 2 0 0 (T.coord a.1) (0 : Coord 1) 1 w' ∧
      W (ι a.2,a.1) z v = w*w') :
    ∃ (p : Seminorm ℂ (CompletedTensor ℂ F)) (q : Seminorm ℂ (CompletedTensor ℂ V)) (c : ℝ)
      (I : MatrixIntegral dg trivialCoeff (fun g ↦ W (1,g)) p q c), 0 < c ∧
      let X := {η : ℝ | Nonempty (ReducedBound I.form
        (fun d ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ ℂ) (M.left d)) R 2 η Ξ₀)}
      IsGreatest X (-3) ∧ ¬ ∃ (μ η a : ℝ) (L : Coord 1 → ℝ), -4 < μ + η ∧ 0 ≤ a ∧
        IsBounded 2 μ Ξ' L ∧ (∀ y, 1 ≤ a * L (U.coord y)) ∧ η ∈ X := by
  let X : Input 2 4 3 (-3) Ξ (middle.jacobian C) (fun _ ↦ 1) :=
    ⟨by norm_num,hc,middle_density hC,fun _ ↦ zero_le_one,
      trivial_bounded (by norm_num) (by norm_num) hc⟩
  have h4 : (2:ℝ)^2 = 4 := by norm_num
  obtain ⟨p,q,c,I,hc₁,hI⟩ := OscillatorChart.first_lift (c := 2) (ν' := 3) (μ := -3)
    (ν := 5) (Ξ' := Ξ) (Ξ := Ξ₀) (W := fun _ ↦ 1) (by rw [h4]; exact X)
    (by rw [h4]; exact hc₀) T measurable_const (by norm_num) unitControl M S he hm
  have hn := opposite_no_convergence T U I 1 1 z v (fun _ ↦ by simp [trivialCoeff])
    ι M.left (fun _ ↦ 1) (fun _ ↦ norm_one)
    (fun y g ↦ by
      rw [← M.first]
      exact hW (g,y))
    hC hB hT hU hc' hc₀ R hr
  refine ⟨p,q,c,I,hc₁,⟨?_,?_⟩,hn⟩
  · rw [show (4:ℝ)-5-loss (2*2) (-3+8-3) = -3 by norm_num [loss]] at hI
    exact hI
  · intro η hη
    by_contra! hgt
    exact hn ⟨-1,η,1,fun _ ↦ 1,by linarith,zero_le_one,trivial_input hc',by simp,hη⟩

/-- For the opposite lift the exponent -3 is optimal. The additional
conclusion forbids every pair of exponents allowed in Definition 7.2. -/
theorem opposite_sharp {D : Type*} [Group D] {W : D × G → Pairing F V}
    (R : D → Coord 2) (he : R 1 = 0) {Ξ₀ : Coord 2 → ℝ} (hc₀ : HC (2/2) 4 5 Ξ₀)
    (ι : H → D) (hr : ∀ y, R (ι y) = pad 1 (U.coord y))
    (M : Move W 1)
    (S : OscillatorChart J 16 W 2 8 4 (R ∘ Prod.fst) (T.coord ∘ Prod.snd))
    (hm : ∀ y v, Measurable fun g ↦ W (1,g) y v)
    (z : F) (v : V)
    (hv : Vacuum.Spherical (fun a : G × H ↦ W (ι a.2,a.1) z v))
    (hW : ∀ a : G × H, ∃ ζ ξ w w', ‖ζ‖ = 1 ∧ ‖ξ‖ = 1 ∧
      Vacuum.CartanValue 2 0 0 (T.coord a.1) (U.coord a.2) ζ w ∧
      Vacuum.CartanValue 2 0 0 (T.coord a.1) (0 : Coord 1) ξ w' ∧
      W (ι a.2,a.1) z v = w*w') :
    ∃ (p : Seminorm ℂ (CompletedTensor ℂ F)) (q : Seminorm ℂ (CompletedTensor ℂ V)) (c : ℝ)
      (I : MatrixIntegral dg trivialCoeff (fun g ↦ W (1,g)) p q c), 0 < c ∧
      let X := {η : ℝ | Nonempty (ReducedBound I.form
        (fun d ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ ℂ) (M.left d)) R 2 η Ξ₀)}
      IsGreatest X (-3) ∧ ¬ ∃ (μ η a : ℝ) (L : Coord 1 → ℝ), -4 < μ + η ∧ 0 ≤ a ∧
        IsBounded 2 μ Ξ' L ∧ (∀ y, 1 ≤ a * L (U.coord y)) ∧ η ∈ X :=
  opposite_sharp_value T U hC hB hT hU hc hc' R he hc₀ ι hr M S hm z v
    (hv.cartanPair (t := fun a ↦ T.coord a.1) (r := fun a ↦ U.coord a.2) hW)

end BMSZ.Analysis.QuaternionicBoundary
