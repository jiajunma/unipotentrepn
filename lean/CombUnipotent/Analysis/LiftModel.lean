import CombUnipotent.Analysis.OscillatorComplex
import CombUnipotent.Analysis.AveragedFamily

/-!
# From the Schrödinger model to the reduced coefficient estimates

The compact action and the Schrödinger integral are the input. Neither
the seminorms on the oscillator factors nor those on the lifted spaces
are postulated.
-/

noncomputable section
namespace BMSZ.Analysis
open Real MeasureTheory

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

/-- Coefficients in a family of normal forms with a common compact action. -/
structure OscillatorChart (K : Type*) [TopologicalSpace K] (l : ℕ)
    (B : H → Pairing F V) (c N N' : ℝ) (t : H → Coord n) (r : H → Coord m) where
  op : K → Model l →ₗ[ℝ] Model l
  cont : Continuous fun p : Model l × K ↦ op p.2 p.1
  u : F →L[ℝ] Model l
  v : V →L[ℝ] Model l
  model : ∀ h y w, InModel op (u y) (v w) c N N' (t h) (r h) (B h y w)

namespace OscillatorChart

/-- Uniform control of two-vector coefficients on arbitrary parameter spaces. -/
theorem controlled [MeasurableSpace H] {B : H → Pairing F V}
    {t : H → Coord n} {r : H → Coord m} (S : OscillatorChart K l B c N N' t r)
    (hm : ∀ y v, Measurable fun h ↦ B h y v) :
    Nonempty (Controlled B (fun h ↦ exp (joint (c / 2) (c ^ 2) N N' (t h) (r h)))) := by
  obtain ⟨p,q,hp,hq,h⟩ := oscillator_coeffBound S.op S.cont S.u S.v
  exact ⟨⟨p,q,hp,hq,fun _ ↦ (exp_pos _).le,h _ _ _ S.model,hm⟩⟩

variable [MeasurableSpace G] {dg : Measure G} {A : G → Pairing E U} {B : H × G → Pairing F V}
  {e : H} {t : H → Coord n}

/-- Lemma 6.11 and the corrected Proposition 6.12 on the very same quotient. -/
theorem first_lift (X : Input c (c ^ 2) ν' μ Ξ' J' W) (Y : HC (c / 2) (c ^ 2) ν Ξ)
    (T : Cartan dg J') (hw : Measurable W) (hd : ν' - N < μ)
    (P : Controlled A (W ∘ T.coord)) (M : Move B e)
    (S : OscillatorChart K l B c N N' (t ∘ Prod.fst) (T.coord ∘ Prod.snd))
    (he : t e = 0) (hm : ∀ y v, Measurable fun g ↦ B (e,g) y v) :
    ∃ (p : Seminorm ℂ (CompletedTensor E F)) (q : Seminorm ℂ (CompletedTensor U V)) (C : ℝ)
      (I : MatrixIntegral dg A (fun g ↦ B (e,g)) p q C),
      0 < C ∧ Nonempty (ReducedBound I.form
        (fun k ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (M.left k)) t c
        (N' - ν - loss (2 * c) (μ + N - ν')) Ξ) := by
  obtain ⟨q,s,hq,hs,h⟩ := oscillator_coeffBound S.op S.cont S.u S.v
  have hb := h _ _ _ S.model
  have h₀ : CoeffBound (fun g ↦ B (e,g)) q s
      (fun g ↦ exp (-(c / 2) * N * mass (T.coord g))) := by
    intro g y v
    simpa [he,joint,mass,mixed] using hb (e,g) y v
  have hm' (x y u v) : AEStronglyMeasurable (fun g ↦ A g x u * B (e,g) y v) dg :=
    ((P.meas x u).mul (hm y v)).aestronglyMeasurable
  obtain ⟨C,hC,⟨I⟩⟩ := lemma_6_11 X T hw hd P.hp hq P.hr hs P.bound h₀ hm'
  refine ⟨_,_,_,I,hC,I.proposition_6_12 X Y T hw (sq_nonneg _)
    (show c ^ 2 = c / 2 * (2 * c) by ring) rfl (by linarith) P.hp hq P.hr hs P.bound
    M.left M.right t ?_ ?_ hm'⟩
  · intro k g y v
    exact (M.first k g y v).symm.trans (M.second k g y v)
  · intro k g y v
    rw [← M.first]
    exact hb (k,g) y v

end OscillatorChart
end BMSZ.Analysis
