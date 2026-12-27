import CombUnipotent.Analysis.DoubleModel
import CombUnipotent.Analysis.DoubleAmbient

/-!
# The four convergence assertions of Proposition 7.4

Apply this theorem to the two iterations constructed by
`proposition_7_4`. The third oscillator chart concerns the full
ambient group. Its restriction is specified on pure tensors alone.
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

  {e : H} {i : G} {M : Move B e} {M' : Move (B ∘ Prod.swap) i}
  {n m r l : ℕ} {c ν ν' μ N N' N'' : ℝ}
  {Ξ W₀ : Coord n → ℝ} {Ξ' J' W : Coord m → ℝ} {Ξ₀ : Coord r → ℝ}
  {L K : Type*} [MeasurableSpace L] [TopologicalSpace K] [CompactSpace K]
  {O : L × H → Pairing (CompletedTensor F J) (CompletedTensor V Z)}
  {j : G → L} {t : L → Coord r}

attribute [local instance] CompletedTensor.polynormable

theorem Iterations.both_growth
    (X : Input c (c ^ 2) ν' μ Ξ' J' W)
    (Y : Density (c / 2) (c ^ 2) ν W₀) (Y' : HC (c / 2) (c ^ 2) ν Ξ)
    (Z₀ : HC (c / 2) (c ^ 2) (ν' + N'') Ξ₀)
    (T : Cartan dh W₀) (T' : Cartan dg J') (hw : Measurable W)
    (hd : 0 < μ + N - ν') (he : 0 < N' + N'' - 2 * ν)
    (hs : 2 * c < μ + N - ν' + (N' + N'' - 2 * ν))
    {P : Controlled A (W ∘ T'.coord)}
    {Q : Controlled B (fun z ↦ exp (joint (c / 2) (c ^ 2) N N'
      (T.coord z.1) (T'.coord z.2)))}
    {D : Controlled C (fun h ↦ exp (-(c / 2) * N'' * mass (T.coord h)))}
    (I : Iterations dh dg P Q D M M')
    (S : OscillatorChart K l O c (N' + N'') N (t ∘ Prod.fst) (T.coord ∘ Prod.snd))
    (hm : ∀ x y, Measurable fun z ↦ O z x y) (ho : DirectSumModel O B C j)
    (R : Move O (j i)) :
    ∃ (p : ReducedBound (I.source.form e)
        (fun h ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (M.left h)) T.coord c
        (N' - ν - loss (2*c) (μ + N - ν')) Ξ)
      (q : ReducedBound (I.target.form i) R.left t c
        (N - (ν' + N'') - loss (2*c) (N' + N'' - 2*ν)) Ξ₀),
      (∀ h x y, Pairing.reduce (I.source.form e) (p.act h x) y =
        I.source.reduced (Move.const A e) M h x y) ∧
      (∀ g x y, Pairing.reduce (I.target.form i) (q.act (j g) x) y =
        I.target.reduced M' (Move.const C i) g x y) ∧
      (∀ k x y, Integrable (fun h ↦ O (k,h) x y) dh) ∧
      ν' - N < μ ∧ ν - N'' < N' - ν - loss (2*c) (μ + N - ν') ∧
      ν - (N' + N'') < -ν ∧
      -N'' < μ + (N - (ν' + N'') - loss (2*c) (N' + N'' - 2*ν)) := by
  obtain ⟨p,hp⟩ := I.source_bound X Y' T' hw T.coord hd P Q
  obtain ⟨U⟩ := S.controlled hm
  obtain ⟨hi,q,hq⟩ := I.ambient_bound T Y Y' Z₀ X.hc he U ho R
  exact ⟨p,q,hp,hq,hi,double_criteria rfl rfl hd he hs⟩

end BMSZ.Analysis
