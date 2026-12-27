import CombUnipotent.Analysis.TrivialLift
import CombUnipotent.Analysis.DoubleData

/-!
# Identification with the ambient oscillator lift in (7.7)

Only the restriction formula on simple vectors is used. In particular
the estimates concern the full ambient group, as required by Definition 7.2.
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
  {a : G → ℝ} {b : H × G → ℝ} {d : H → ℝ}
  {P : Controlled A a} {Q : Controlled B b} {D : Controlled C d}
  {e : H} {i : G} {M : Move B e} {N : Move (B ∘ Prod.swap) i}
variable {L : Type*} [MeasurableSpace L]
  {O : L × H → Pairing (CompletedTensor F J) (CompletedTensor V Z)}
  {w : L × H → ℝ} {j : G → L} {n m r : ℕ}
  {c ν ν' μ a₀ a₁ a₂ : ℝ} {Ξ J₀ : Coord n → ℝ} {Ξ' J' W : Coord m → ℝ}
  {Ξ₀ : Coord r → ℝ} {t : L → Coord r}

/-- Coefficient version of the oscillator direct sum after (7.8). -/
def DirectSumModel (O : L × H → Pairing (CompletedTensor F J) (CompletedTensor V Z))
    (B : H × G → Pairing F V) (C : H → Pairing J Z) (j : G → L) : Prop :=
  ∀ g h x y u v, O (j g,h) (pureTensor x y) (pureTensor u v) = B (h,g) x u * C h y v

namespace Iterations
variable (I : Iterations dh dg P Q D M N)

theorem direct_sum_coeff (R : Controlled O w) (ho : DirectSumModel O B C j) (g h) :
    O (j g,h) = (I.target.step g).integrand h := by
  refine tensor_ext _ _ ?_ ((I.target.step g).cont h) (fun x y u v ↦
    (ho g h x y u v).trans ((I.target.step g).pure h x y u v).symm)
  apply pairing_continuous _ R.hp R.hr (C := w (j g,h))
  intro x y
  exact (R.bound (j g,h) x y).trans_eq (by ring)

theorem direct_sum_pair (R : Controlled O w) (ho : DirectSumModel O B C j) (g x y) :
    I.target.form g x y = ∫ h, O (j g,h) x y ∂dh := by
  simp_rw [I.direct_sum_coeff R ho]
  rfl

/-- The reverse inner quotient carries the entire ambient action.
Its restricted coefficients are exactly those integrated on the right. -/
theorem ambient_bound (T : Cartan dh J₀)
    (Y : Density (c / 2) (c ^ 2) ν J₀) (Z₀ : HC (c / 2) (c ^ 2) ν Ξ)
    (Z' : HC (c / 2) (c ^ 2) (ν' + a₂) Ξ₀)
    (hc : 0 < c) (he : 0 < a₁ + a₂ - 2 * ν)
    (R : Controlled O (fun z ↦ exp (joint (c / 2) (c ^ 2) (a₁ + a₂) a₀ (t z.1) (T.coord z.2))))
    (ho : DirectSumModel O B C j) (S : Move O (j i)) :
    (∀ k x y, Integrable (fun h ↦ O (k,h) x y) dh) ∧
    ∃ d : ReducedBound (I.target.form i) S.left t c
        (a₀ - (ν' + a₂) - loss (2*c) (a₁ + a₂ - 2*ν)) Ξ₀,
      ∀ g x y, Pairing.reduce (I.target.form i) (d.act (j g) x) y =
        I.target.reduced N (Move.const C i) g x y := by
  obtain ⟨hi,d,hd⟩ := trivial_lift T Y Z₀ Z' hc he R S _ (I.direct_sum_pair R ho i)
  refine ⟨hi,d,?_⟩
  intro g x y
  obtain ⟨x,rfl⟩ := (I.target.form i).ker.mkQ_surjective x
  obtain ⟨y,rfl⟩ := (I.target.form i).flip.ker.mkQ_surjective y
  exact (hd (j g) x y).trans (I.direct_sum_pair R ho g x y).symm

/-- The first lift on the left of (7.7) has the predicted exponent on
its actual radical quotient. -/
theorem source_bound (X : Input c (c ^ 2) ν' μ Ξ' J' W)
    (Z₀ : HC (c / 2) (c ^ 2) ν Ξ) (T' : Cartan dg J') (hw : Measurable W)
    (t : H → Coord n) (hD : 0 < μ + a₀ - ν')
    (R : Controlled A (W ∘ T'.coord))
    (S : Controlled B (fun z ↦ exp (joint (c / 2) (c ^ 2) a₀ a₁ (t z.1) (T'.coord z.2)))) :
    ∃ d : ReducedBound (I.source.form e)
        (fun h ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (M.left h)) t c
        (a₁ - ν - loss (2*c) (μ + a₀ - ν')) Ξ,
      ∀ g x y, Pairing.reduce (I.source.form e) (d.act g x) y =
        I.source.reduced (Move.const A e) M g x y := by
  obtain ⟨d⟩ := (I.source.step e).proposition_6_12 X Z₀ T' hw (sq_nonneg c)
    (show c ^ 2 = c / 2 * (2*c) by ring) rfl hD R.hp S.hp R.hr S.hr R.bound
    M.left M.right t (N' := a₁) (fun g k y v ↦ (M.first g k y v).symm.trans (M.second g k y v))
    (fun g k y v ↦ (congrArg norm (M.first g k y v).symm).le.trans (S.bound (g,k) y v))
    (fun x y u v ↦ ((R.meas x u).mul
      ((S.meas y v).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
  refine ⟨d,?_⟩
  intro g x y
  obtain ⟨x,rfl⟩ := (I.source.form e).ker.mkQ_surjective x
  obtain ⟨y,rfl⟩ := (I.source.form e).flip.ker.mkQ_surjective y
  exact (congrArg (fun z ↦ Pairing.reduce (I.source.form e) z
    ((I.source.form e).flip.ker.mkQ y)) (d.act_mk g x)).trans
    (I.source.translate_left (Move.const A e) M g x y).symm

end Iterations
end BMSZ.Analysis
