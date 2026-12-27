import CombUnipotent.Analysis.StandardControlLift
import CombUnipotent.Analysis.DoubleGrowth

/-!
# Both growth estimates for the same integrals and comparison of Proposition 7.4
-/

noncomputable section
namespace BMSZ.Analysis
open Real MeasureTheory

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
variable {J Z : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup Z] [Module ℂ Z]
  [TopologicalSpace J] [TopologicalSpace Z]
  {A : G → Pairing E U} {B : H × G → Pairing F V} {C : H → Pairing J Z}
  {e : H} {i : G}
  {n m l l' : ℕ} {c ν ν' μ N N' N'' : ℝ}
  {Ξ W₀ : Coord n → ℝ} {Ξ' J' : Coord m → ℝ}
  {K L : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace L] [CompactSpace L]
  [Module ℝ F] [IsScalarTower ℝ ℂ F] [ContinuousSMul ℂ F]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] [ContinuousSMul ℂ V]
  [Module ℝ J] [IsScalarTower ℝ ℂ J] [ContinuousSMul ℂ J]
  [Module ℝ Z] [IsScalarTower ℝ ℂ Z] [ContinuousSMul ℂ Z]

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] [IsTopologicalAddGroup J]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ F] [PolynormableSpace ℂ J]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology J]

variable {r l₀ : ℕ} {Ξ₀ : Coord r → ℝ} {L₀ K₀ : Type*} [MeasurableSpace L₀]
  [TopologicalSpace K₀] [CompactSpace K₀]
  {O : L₀ × H → Pairing (CompletedTensor F J) (CompletedTensor V Z)}
  {j : G → L₀} {t : L₀ → Coord r}

attribute [local instance] CompletedTensor.polynormable

theorem proposition_7_4_growth [SFinite dh] [SFinite dg]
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
    (M : Move B e) (M' : Move (B ∘ Prod.swap) i)
    (Z₀ : HC (c / 2) (c ^ 2) (ν' + N'') Ξ₀)
    (S₀ : OscillatorChart K₀ l₀ O c (N' + N'') N (t ∘ Prod.fst) (T.coord ∘ Prod.snd))
    (hm₀ : ∀ x y, Measurable fun z ↦ O z x y) (ho : DirectSumModel O B C j)
    (R₀ : Move O (j i)) :
    ∃ (w : Coord m → ℝ) (P' : Controlled A (w ∘ T'.coord)),
      Continuous w ∧ (∀ r, 0 < w r) ∧ IsBounded c μ Ξ' w ∧ Measurable (w ∘ T'.coord) ∧
      (∀ g, f g ≤ w (T'.coord g)) ∧ RadialPolynomial.BoundedOn d c μ Ξ' (w ∘ T'.coord) ∧
      P'.p = P.p ∧ P'.r = P.r ∧
    ∃ (Q : Controlled B (fun z ↦ exp (joint (c / 2) (c ^ 2) N N'
        (T.coord z.1) (T'.coord z.2))))
      (D : Controlled C (fun h ↦ exp (-(c / 2) * N'' * mass (T.coord h))))
      (I : Iterations dh dg P' Q D M M') (Ω : DoubleIntegral dh dg A B C)
      (φ : I.LeftLift ≃L[ℂ] I.RightLift),
      (∀ x y, Ω.form x y = I.left.form (I.fromLeft x) (I.fromLeftDual y)) ∧
      (∀ x y, Ω.form x y = I.right.form (I.fromRight x) (I.fromRightDual y)) ∧
      (∀ x, φ (I.left.form.ker.mkQ (I.fromLeft x)) = I.right.form.ker.mkQ (I.fromRight x)) ∧
      (∀ (T₀ : Paired J Z) (h : ∀ g, T₀.preserves (C g)) x,
        φ ((I.actionLeft T₀ h).fst x) = (I.actionRight T₀ h).fst (φ x)) ∧
    ∃ (p : ReducedBound (I.source.form e)
        (fun h ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (M.left h)) T.coord c
        (N' - ν - loss (2*c) (μ + N - ν')) Ξ)
      (q : ReducedBound (I.target.form i) R₀.left t c
        (N - (ν' + N'') - loss (2*c) (N' + N'' - 2*ν)) Ξ₀),
      (∀ h x y, Pairing.reduce (I.source.form e) (p.act h x) y =
        I.source.reduced (Move.const A e) M h x y) ∧
      (∀ g x y, Pairing.reduce (I.target.form i) (q.act (j g) x) y =
        I.target.reduced M' (Move.const C i) g x y) ∧
      (∀ k x y, Integrable (fun h ↦ O (k,h) x y) dh) ∧
      ν' - N < μ ∧ ν - N'' < N' - ν - loss (2*c) (μ + N - ν') ∧
      ν - (N' + N'') < -ν ∧
      -N'' < μ + (N - (ν' + N'') - loss (2*c) (N' + N'' - 2*ν)) := by
  obtain ⟨w,P',hw,hp,hb,hwm,hf',hB,h₁,h₂,Q,D,I,Ω,φ,hL,hR,hφ,ha⟩ :=
    proposition_7_4_paper hc H' D' Y Y' T T' ht ht' hd he hs hf P S R hm hm' M M'
  let X : Input c (c ^ 2) ν' μ Ξ' J' w := ⟨hc,H',D',fun r ↦ (hp r).le,hb⟩
  exact ⟨w,P',hw,hp,hb,hwm,hf',hB,h₁,h₂,Q,D,I,Ω,φ,hL,hR,hφ,ha,
    I.both_growth X Y Y' Z₀ T T' hw.measurable hd he hs S₀ hm₀ ho R₀⟩

end BMSZ.Analysis
