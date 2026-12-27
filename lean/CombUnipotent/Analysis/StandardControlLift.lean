import CombUnipotent.Analysis.StandardControl
import CombUnipotent.Analysis.DoubleModel

/-!
# Oscillator lifts for arbitrary controls of Definition 6.5

Integrals of the scalar majorants use their continuous replacements.
The integrated matrix coefficients and all seminorms stay unchanged.
-/

noncomputable section
namespace BMSZ.Analysis
open Real MeasureTheory

section First
variable {E F U V K H G : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace F] [ContinuousSMul ℂ F]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace V] [ContinuousSMul ℂ V]
  [TopologicalSpace K] [CompactSpace K]
  {l n m : ℕ} {c ν ν' μ N N' : ℝ}
  {Ξ : Coord n → ℝ} {Ξ' J' W : Coord m → ℝ}

namespace OscillatorChart
variable [MeasurableSpace G] {dg : Measure G} {A : G → Pairing E U} {B : H × G → Pairing F V}
  {e : H} {t : H → Coord n}

/-- Lemma 6.11 and the corrected Proposition 6.12 on the very same quotient. -/
theorem first_lift_standard (X : Input c (c ^ 2) ν' μ Ξ' J' W) (Y : HC (c / 2) (c ^ 2) ν Ξ)
    (T : Cartan dg J') (hd : ν' - N < μ)
    (P : Controlled A (W ∘ T.coord)) (M : Move B e)
    (S : OscillatorChart K l B c N N' (t ∘ Prod.fst) (T.coord ∘ Prod.snd))
    (he : t e = 0) (hm : ∀ y v, Measurable fun g ↦ B (e,g) y v) :
    ∃ (p : Seminorm ℂ (CompletedTensor E F)) (q : Seminorm ℂ (CompletedTensor U V)) (C : ℝ)
      (I : MatrixIntegral dg A (fun g ↦ B (e,g)) p q C),
      0 < C ∧ Nonempty (ReducedBound I.form
        (fun k ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (M.left k)) t c
        (N' - ν - loss (2 * c) (μ + N - ν')) Ξ) := by
  obtain ⟨w,hc,_,hw,⟨X'⟩⟩ := X.regularize
  exact first_lift X' Y T hc.measurable hd (P.mono fun g ↦ hw (T.coord g)) M S he hm

theorem first_lift_paper
    (hc : 0 < c) (H' : HC (c / 2) (c ^ 2) ν' Ξ')
    (D : Density (c / 2) (c ^ 2) ν' J') (Y : HC (c / 2) (c ^ 2) ν Ξ)
    (T : Cartan dg J') (hd : ν' - N < μ)
    {σ : Type*} {d : RadialPolynomial.Geometry T.coord σ} {f : G → ℝ}
    (hf : RadialPolynomial.BoundedOn d c μ Ξ' f) (P : Controlled A f) (M : Move B e)
    (S : OscillatorChart K l B c N N' (t ∘ Prod.fst) (T.coord ∘ Prod.snd))
    (he : t e = 0) (hm : ∀ y v, Measurable fun g ↦ B (e,g) y v) :
    ∃ (p : Seminorm ℂ (CompletedTensor E F)) (q : Seminorm ℂ (CompletedTensor U V)) (C : ℝ)
      (I : MatrixIntegral dg A (fun g ↦ B (e,g)) p q C),
      0 < C ∧ Nonempty (ReducedBound I.form
        (fun k ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (M.left k)) t c
        (N' - ν - loss (2 * c) (μ + N - ν')) Ξ) := by
  obtain ⟨w,hu,hp,hb,hw⟩ := (RadialPolynomial.standard_iff d hc H' f).mp hf
  let X : Input c (c ^ 2) ν' μ Ξ' J' w := ⟨hc,H',D,fun r ↦ (hp r).le,hb⟩
  exact first_lift X Y T hu.measurable hd (P.mono hw) M S he hm

end OscillatorChart
end First

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
variable {J Z : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup Z] [Module ℂ Z]
  [TopologicalSpace J] [TopologicalSpace Z]
  {A : G → Pairing E U} {B : H × G → Pairing F V} {C : H → Pairing J Z}
  {e : H} {i : G}
  {n m l l' : ℕ} {c ν ν' μ N N' N'' : ℝ}
  {Ξ W₀ : Coord n → ℝ} {Ξ' J' W : Coord m → ℝ}
  {K L : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace L] [CompactSpace L]
  [Module ℝ F] [IsScalarTower ℝ ℂ F] [ContinuousSMul ℂ F]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] [ContinuousSMul ℂ V]
  [Module ℝ J] [IsScalarTower ℝ ℂ J] [ContinuousSMul ℂ J]
  [Module ℝ Z] [IsScalarTower ℝ ℂ Z] [ContinuousSMul ℂ Z]

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] [IsTopologicalAddGroup J]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ F] [PolynormableSpace ℂ J]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology J]

/-- The original completed integrals, the same maps to the two quotients
and the same intertwining identity as in Proposition 7.4. -/
def LiftComparison (dh : Measure H) (dg : Measure G) {a : G → ℝ} (P : Controlled A a)
    (B : H × G → Pairing F V) (C : H → Pairing J Z) (M : Move B e) (M' : Move (B ∘ Prod.swap) i)
    (c N N' N'' : ℝ) (t : H → Coord n) (r : G → Coord m) : Prop :=
    ∃ (Q : Controlled B (fun z ↦ exp (joint (c / 2) (c ^ 2) N N'
        (t z.1) (r z.2))))
      (D : Controlled C (fun h ↦ exp (-(c / 2) * N'' * mass (t h))))
      (I : Iterations dh dg P Q D M M') (Ω : DoubleIntegral dh dg A B C)
      (φ : I.LeftLift ≃L[ℂ] I.RightLift),
      (∀ x y, Ω.form x y = I.left.form (I.fromLeft x) (I.fromLeftDual y)) ∧
      (∀ x y, Ω.form x y = I.right.form (I.fromRight x) (I.fromRightDual y)) ∧
      (∀ x, φ (I.left.form.ker.mkQ (I.fromLeft x)) = I.right.form.ker.mkQ (I.fromRight x)) ∧
      ∀ (T₀ : Paired J Z) (h : ∀ g, T₀.preserves (C g)) x,
        φ ((I.actionLeft T₀ h).fst x) = (I.actionRight T₀ h).fst (φ x)

theorem proposition_7_4_standard [SFinite dh] [SFinite dg]
    (X : Input c (c ^ 2) ν' μ Ξ' J' W)
    (Y : Density (c / 2) (c ^ 2) ν W₀) (Y' : HC (c / 2) (c ^ 2) ν Ξ)
    (T : Cartan dh W₀) (T' : Cartan dg J')
    (ht : Measurable T.coord) (ht' : Measurable T'.coord)
    (hd : 0 < μ + N - ν') (he : 0 < N' + N'' - 2 * ν)
    (hs : 2 * c < μ + N - ν' + (N' + N'' - 2 * ν))
    (P : Controlled A (W ∘ T'.coord))
    (S : OscillatorChart K l B c N N' (T.coord ∘ Prod.fst) (T'.coord ∘ Prod.snd))
    (R : OscillatorChart L l' C c N N'' T.coord (fun _ ↦ (0 : Coord 0)))
    (hm : ∀ y v, Measurable fun z ↦ B z y v) (hm' : ∀ j z, Measurable fun h ↦ C h j z)
    (M : Move B e) (M' : Move (B ∘ Prod.swap) i) :
    ∃ (w : Coord m → ℝ) (P' : Controlled A (w ∘ T'.coord)),
      Continuous w ∧ (∀ r, 0 < w r) ∧ (∀ r, W r ≤ w r) ∧ IsBounded c μ Ξ' w ∧
      P'.p = P.p ∧ P'.r = P.r ∧ LiftComparison dh dg P' B C M M' c N N' N'' T.coord T'.coord := by
  obtain ⟨w,hc,hp,hw,⟨X'⟩⟩ := X.regularize
  let P' : Controlled A (w ∘ T'.coord) := P.mono (fun g ↦ hw (T'.coord g))
  exact ⟨w,P',hc,hp,hw,X'.bounded,rfl,rfl,
    proposition_7_4 X' Y Y' T T' ht ht' hc.measurable hd he hs P' S R hm hm' M M'⟩

theorem proposition_7_4_paper [SFinite dh] [SFinite dg]
    (hc : 0 < c) (H' : HC (c / 2) (c ^ 2) ν' Ξ')
    (D' : Density (c / 2) (c ^ 2) ν' J')
    (Y : Density (c / 2) (c ^ 2) ν W₀) (Y' : HC (c / 2) (c ^ 2) ν Ξ)
    (T : Cartan dh W₀) (T' : Cartan dg J')
    (ht : Measurable T.coord) (ht' : Measurable T'.coord)
    (hd : 0 < μ + N - ν') (he : 0 < N' + N'' - 2 * ν)
    (hs : 2 * c < μ + N - ν' + (N' + N'' - 2 * ν))
    {σ : Type*} {d : RadialPolynomial.Geometry T'.coord σ} {f : G → ℝ}
    (hf : RadialPolynomial.BoundedOn d c μ Ξ' f) (P : Controlled A f)
    (S : OscillatorChart K l B c N N' (T.coord ∘ Prod.fst) (T'.coord ∘ Prod.snd))
    (R : OscillatorChart L l' C c N N'' T.coord (fun _ ↦ (0 : Coord 0)))
    (hm : ∀ y v, Measurable fun z ↦ B z y v) (hm' : ∀ j z, Measurable fun h ↦ C h j z)
    (M : Move B e) (M' : Move (B ∘ Prod.swap) i) :
    ∃ (w : Coord m → ℝ) (P' : Controlled A (w ∘ T'.coord)),
      Continuous w ∧ (∀ r, 0 < w r) ∧ IsBounded c μ Ξ' w ∧ Measurable (w ∘ T'.coord) ∧
      (∀ g, f g ≤ w (T'.coord g)) ∧ RadialPolynomial.BoundedOn d c μ Ξ' (w ∘ T'.coord) ∧
      P'.p = P.p ∧ P'.r = P.r ∧ LiftComparison dh dg P' B C M M' c N N' N'' T.coord T'.coord := by
  obtain ⟨w,hc',hp,htw,hw,hb,⟨X'⟩⟩ := hf.standard hc H' D' ht'
  let P' : Controlled A (w ∘ T'.coord) := P.mono hw
  exact ⟨w,P',hc',hp,X'.bounded,htw,hw,hb,rfl,rfl,
    proposition_7_4 X' Y Y' T T' ht ht' hc'.measurable hd he hs P' S R hm hm' M M'⟩

end BMSZ.Analysis
