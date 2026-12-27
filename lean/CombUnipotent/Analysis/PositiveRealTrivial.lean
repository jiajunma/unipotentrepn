import CombUnipotent.Analysis.PositiveRealIntegral

/-!
# Rallis quotients for the trivial representation

Here the first factor of the matrix integral is the scalar field itself.
The trivial input estimate, absolute convergence and nonvanishing all
follow from the source data and the oscillator model.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.Rallis
open MeasureTheory

variable {G H : Type*} [MeasurableSpace G] {dg : Measure G}
  {s : Kind} {n k d l m : ℕ}
  {F V : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [Module ℝ F] [IsScalarTower ℝ ℂ F] [ContinuousSMul ℂ F]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] [ContinuousSMul ℂ V]
  {M : Type*} [TopologicalSpace M] [CompactSpace M]
  {B : G → Pairing F V}

/-- The pairing of the trivial representation with its dual. -/
def trivialCoeff (_ : G) : Pairing ℂ ℂ := LinearMap.mul ℂ ℂ

omit [MeasurableSpace G] in
theorem trivial_bound :
    CoeffBound (trivialCoeff (G := G)) (normSeminorm ℂ ℂ) (normSeminorm ℂ ℂ) (fun _ ↦ 1) := by
  intro g x u
  change ‖x * u‖ ≤ ‖x‖ * ‖u‖ * 1
  rw [norm_mul,mul_one]

variable {Ξ J : Coord n → ℝ}
  (hm : Member s k d) (hΞ : HC ((source s).mult / 2) (source s).beta ((source s).nu d) Ξ)
  (hD : Density ((source s).mult / 2) (source s).beta ((source s).nu d) J)
  (D : Cartan dg J)
  (b : M → Model m →ₗ[ℝ] Model m) (hb : Continuous fun z : Model m × M ↦ b z.2 z.1)
  (i : F →L[ℝ] Model m) (j : V →L[ℝ] Model m)
  (hB : ∀ g y v, InModel b (i y) (j v) (source s).mult d (s.doubled k)
    (D.coord g) (0 : Coord 0) (B g y v))
  (hmeas : ∀ y v, AEStronglyMeasurable (fun g ↦ B g y v) dg)

include hm hΞ hD D b hb i j hB hmeas

theorem trivial_matrix :
    ∃ p q c, 0 < c ∧ Nonempty (MatrixIntegral dg trivialCoeff B p q c) := by
  let X : Input (source s).mult ((source s).mult ^ 2) ((source s).nu d)
      (-(source s).nu d) Ξ J (fun _ ↦ 1) :=
    ⟨Data.mult_pos _,hΞ,hD,fun _ ↦ zero_le_one,
      trivial_bounded (Data.mult_pos _).le (Kind.beta_pos _).le hΞ⟩
  have hmargin : (source s).nu d - s.doubled k < -(source s).nu d := by
    have he : 0 ≤ (source s).extra := by cases source s <;> norm_num [Kind.extra]
    linarith [margin hm]
  obtain ⟨q,w,hq,hw,hh⟩ := oscillator_coeffBound b hb i j
  have h := hh B D.coord (fun _ ↦ (0 : Coord 0)) hB
  simp only [joint_right_zero] at h
  have hn : Continuous (normSeminorm ℂ ℂ) := continuous_norm
  have h' (x : ℂ) (y : F) (u : ℂ) (v : V) :
      AEStronglyMeasurable (fun g ↦ trivialCoeff g x u * B g y v) dg :=
    (hmeas y v).const_mul (x*u)
  obtain ⟨c,hc,hI⟩ := lemma_6_11 X D measurable_const hmargin hn hq hn hw trivial_bound h h'
  exact ⟨_,_,c,hc,hI⟩

variable [Group G] [MeasurableMul G] [dg.IsMulRightInvariant] [IsTopologicalAddGroup F]
  [Group H]

/-- The source group acts trivially on the scalar factor. -/
theorem trivial_7_10 (hg : dg ≠ 0) (a : G → Coord l →L[ℝ] Coord l)
    (T : Target H B) (σ : G → F →L[ℂ] F)
    (hcomm : ∀ h g y, T.act h (σ g y) = σ g (T.act h y))
    (hσ : ∀ g t y v, B g (σ t y) v = B (g * t) y v)
    (hirr : Irreducible (fun h ↦
      (T.onFull (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) σ hcomm h).toLinearMap))
    {y : F} {v : V} (hy : ∀ g, B g y v = (diagonal a (test l) g : ℂ)) :
    let ρ := fun _ : G ↦ ContinuousLinearMap.id ℂ ℂ
    (∃ μ : ℝ, (source s).nu d + (source s).extra - s.doubled k < μ ∧
      IsBounded (source s).mult μ Ξ (fun _ ↦ 1)) ∧
    ∃ p q c, ∃ I : MatrixIntegral dg trivialCoeff B p q c, 0 < c ∧
      Target.rel ρ σ = I.form.ker ∧
      ∃ e : (CompletedTensor ℂ F ⧸ Target.rel ρ σ) ≃L[ℂ] (CompletedTensor ℂ F ⧸ I.form.ker),
        (∀ z, e ((Target.rel ρ σ).mkQ z) = I.form.ker.mkQ z) ∧
        ∀ h z, e (T.onFull ρ σ hcomm h z) = T.onQuotient I h (e z) := by
  obtain ⟨p,q,c,hc,⟨I⟩⟩ := trivial_matrix hm hΞ hD D b hb i j hB hmeas
  have h := matrix_7_10 I hm hΞ hg a T (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) σ hcomm
    (fun _ _ _ _ ↦ rfl) hσ hirr (x := 1) (u := 1) (fun _ ↦ one_mul _) hy
  exact ⟨h.1,p,q,c,I,hc,h.2⟩

end BMSZ.Analysis.Positive.Rallis
