import CombUnipotent.Analysis.PositiveRealModel
import CombUnipotent.Analysis.ActualExtensionHaar
import CombUnipotent.Analysis.OscillatorComplex

/-!
# Constructing the positive integral pairing in Theorem 6.15

The full oscillator model constructs the matrix integral. The two
smaller oscillator models prove positivity on the corresponding
quotient. Neither a measurable choice of the given scalar majorant nor
a preassigned continuous integral form is required.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory CompletedTensor

variable {G : Type*} [MeasurableSpace G] {dg : Measure G}
  {s : Kind} {n d N l : ℕ} {μ : ℝ}
  {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V}
  {p : Seminorm ℂ E} {r : Seminorm ℂ U}

/-- Overconvergence implies the strict ordinary margin needed to define
(6.8). A larger continuous scalar control is available for the integral. -/
theorem Data.matrix (D : Data dg s n d N μ)
    {q : Seminorm ℂ F} {w : Seminorm ℂ V}
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (hw : Continuous w)
    (hA : CoeffBound A p r (D.U ∘ D.T.coord))
    (hB : CoeffBound B q w (fun g ↦ Real.exp (-(s.mult / 2) * N * mass (D.T.coord g))))
    (hm : ∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg) :
    ∃ C : ℝ, 0 < C ∧ Nonempty (MatrixIntegral dg A B (tensorGauge hp hq) (tensorGauge hr hw) C) := by
  obtain ⟨W,hW,hpos,hle,hb⟩ :=
    ActualExtension.regularize (Data.mult_pos s).le D.H D.bounded
  have hA' : CoeffBound A p r (W ∘ D.T.coord) := fun g x u ↦
    (hA g x u).trans (mul_le_mul_of_nonneg_left (hle _) (mul_nonneg
      (apply_nonneg _ _) (apply_nonneg _ _)))
  let Y : Input s.mult (s.mult ^ 2) (s.nu d) μ D.Ξ D.J W :=
    ⟨Data.mult_pos s,D.H,D.Y,fun t ↦ (hpos t).le,hb⟩
  have he : 0 ≤ s.extra := by cases s <;> norm_num [Kind.extra]
  exact lemma_6_11 Y D.T hW.measurable (N := N) (by linarith [D.over])
    hp hq hr hw hA' hB hm

variable [Module ℝ F] [IsScalarTower ℝ ℂ F] [ContinuousSMul ℂ F]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] [ContinuousSMul ℂ V]
  {M : Type*} [TopologicalSpace M] [CompactSpace M]

/-- Absolute convergence and the completed tensor form from the full
oscillator realization at zero target Cartan parameter. -/
theorem Data.matrix_of_model (D : Data dg s n d N μ)
    (hp : Continuous p) (hr : Continuous r) (hA : CoeffBound A p r (D.U ∘ D.T.coord))
    (a : M → Model l →ₗ[ℝ] Model l) (ha : Continuous fun z : Model l × M ↦ a z.2 z.1)
    (i : F →L[ℝ] Model l) (j : V →L[ℝ] Model l)
    (hB : ∀ g y v, InModel a (i y) (j v) s.mult d N (D.T.coord g) (0 : Coord 0) (B g y v))
    (hm : ∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg) :
    ∃ P Q, ∃ C : ℝ, 0 < C ∧ Nonempty (MatrixIntegral dg A B P Q C) := by
  obtain ⟨q,w,hq,hw,hh⟩ := oscillator_coeffBound a ha i j
  have hb := hh B D.T.coord (fun _ ↦ (0 : Coord 0)) hB
  simp only [joint_right_zero] at hb
  exact ⟨_,_,D.matrix hp hq hr hw hA hb hm⟩

variable [Group G] {H : Type*} [Group H]
  {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {K : Subgroup G} {π : Action G P} {τ : Action G Q}
  {D : Data dg s n d N μ} {X Z : Type*}
  [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
  [IsTopologicalAddGroup U] [IsTopologicalAddGroup V]
  {J : E →L⋆[ℂ] U} {L : F →L⋆[ℂ] V} {W : Prop}

/-- Simultaneous existence of the bilinear integral and the invariant
inner product on its left radical quotient. -/
theorem SmoothSplit.from_model_6_15 (R : SmoothSplit D K π τ X Z A B J L)
    (hJ : DenseRange J) (hL : DenseRange L)
    (chh : CHH88 dg τ W)
    (edge : (((s = .C ∨ s = .M) ∧ d = 0) ∨ (s = .D ∧ d = 2)) → W)
    (hls : HLS11 dg K π τ D.xi W)
    (T : Target H B) (he : ∀ h y, L (T.act h y) = T.dual h (L y))
    (hp : Continuous p) (hr : Continuous r) (hA : CoeffBound A p r (D.U ∘ D.T.coord))
    (a : M → Model l →ₗ[ℝ] Model l) (ha : Continuous fun z : Model l × M ↦ a z.2 z.1)
    (i : F →L[ℝ] Model l) (j : V →L[ℝ] Model l)
    (hB : ∀ g y v, InModel a (i y) (j v) s.mult d N (D.T.coord g) (0 : Coord 0) (B g y v))
    (hm : ∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg) :
    ∃ p' q' c, ∃ I : MatrixIntegral dg A B p' q' c, 0 < c ∧
      (realize I.form (conjMap J L)).ker = I.form.ker ∧
      ∃ H₀ : Form (CompletedTensor E F ⧸ I.form.ker),
        UnitaryForm (fun h ↦ T.onQuotient I h) H₀ ∧
        ∀ x y, H₀ (I.form.ker.mkQ x) (I.form.ker.mkQ y) = I.form y (conjMap J L x) := by
  obtain ⟨p',q',c,hc,⟨I⟩⟩ := D.matrix_of_model hp hr hA a ha i j hB hm
  obtain ⟨H₀,hu,hrep,_⟩ := R.theorem_6_15 I hJ hL chh edge hls T he
  exact ⟨p',q',c,I,hc,R.ker_eq I hJ hL chh edge hls,H₀,hu,hrep⟩

end BMSZ.Analysis.Positive
