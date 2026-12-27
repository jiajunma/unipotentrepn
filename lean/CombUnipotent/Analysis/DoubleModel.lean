import CombUnipotent.Analysis.DoubleAction
import CombUnipotent.Analysis.DoubleHaar
import CombUnipotent.Analysis.LiftModel

/-!
# Proposition 7.4 under the corrected numerical hypotheses

The two compact actions can be different. The coefficient of the
last oscillator is restricted to the intermediate group.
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
  {Ξ W₀ : Coord n → ℝ} {Ξ' J' W : Coord m → ℝ}
  {K L : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace L] [CompactSpace L]
  [Module ℝ F] [IsScalarTower ℝ ℂ F] [ContinuousSMul ℂ F]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] [ContinuousSMul ℂ V]
  [Module ℝ J] [IsScalarTower ℝ ℂ J] [ContinuousSMul ℂ J]
  [Module ℝ Z] [IsScalarTower ℝ ℂ Z] [ContinuousSMul ℂ Z]

theorem OscillatorChart.restricted
    {t : H → Coord n} (S : OscillatorChart L l' C c N N'' t (fun _ ↦ (0 : Coord 0)))
    (hm : ∀ j z, Measurable fun h ↦ C h j z) :
    Nonempty (Controlled C (fun h ↦ exp (-(c / 2) * N'' * mass (t h)))) := by
  simpa only [joint_right_zero] using S.controlled hm

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] [IsTopologicalAddGroup J]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ F] [PolynormableSpace ℂ J]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology J]

/-- The original triple is used on both sides of (7.7). All four
integrations, the two quotient maps, and the intertwiner are constructed. -/
theorem proposition_7_4 [SFinite dh] [SFinite dg]
    (X : Input c (c ^ 2) ν' μ Ξ' J' W)
    (Y : Density (c / 2) (c ^ 2) ν W₀) (Y' : HC (c / 2) (c ^ 2) ν Ξ)
    (T : Cartan dh W₀) (T' : Cartan dg J')
    (ht : Measurable T.coord) (ht' : Measurable T'.coord) (hw : Measurable W)
    (hd : 0 < μ + N - ν') (he : 0 < N' + N'' - 2 * ν)
    (hs : 2 * c < μ + N - ν' + (N' + N'' - 2 * ν))
    (P : Controlled A (W ∘ T'.coord))
    (S : OscillatorChart K l B c N N' (T.coord ∘ Prod.fst) (T'.coord ∘ Prod.snd))
    (R : OscillatorChart L l' C c N N'' T.coord (fun _ ↦ (0 : Coord 0)))
    (hm : ∀ y v, Measurable fun z ↦ B z y v) (hm' : ∀ j z, Measurable fun h ↦ C h j z)
    (M : Move B e) (M' : Move (B ∘ Prod.swap) i) :
    ∃ (Q : Controlled B (fun z ↦ exp (joint (c / 2) (c ^ 2) N N'
        (T.coord z.1) (T'.coord z.2))))
      (D : Controlled C (fun h ↦ exp (-(c / 2) * N'' * mass (T.coord h))))
      (I : Iterations dh dg P Q D M M') (Ω : DoubleIntegral dh dg A B C)
      (φ : I.LeftLift ≃L[ℂ] I.RightLift),
      (∀ x y, Ω.form x y = I.left.form (I.fromLeft x) (I.fromLeftDual y)) ∧
      (∀ x y, Ω.form x y = I.right.form (I.fromRight x) (I.fromRightDual y)) ∧
      (∀ x, φ (I.left.form.ker.mkQ (I.fromLeft x)) = I.right.form.ker.mkQ (I.fromRight x)) ∧
      ∀ (T₀ : Paired J Z) (h : ∀ g, T₀.preserves (C g)) x,
        φ ((I.actionLeft T₀ h).fst x) = (I.actionRight T₀ h).fst (φ x) := by
  obtain ⟨Q⟩ := S.controlled hm
  obtain ⟨D⟩ := R.restricted hm'
  have bnd := double_bounds X Y Y' T T' ht ht' hw (sq_nonneg c)
    (show c ^ 2 = c / 2 * (2 * c) by ring) rfl hd he hs
  obtain ⟨I,Ω,φ,h₁,h₂,hφ⟩ := Iterations.exists_equiv P Q D M M' bnd
  exact ⟨Q,D,I,Ω,φ,h₁,h₂,hφ,fun T₀ h ↦ I.intertwines T₀ h hφ⟩

end BMSZ.Analysis
