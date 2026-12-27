import CombUnipotent.Analysis.WeakSmoothFamily
import CombUnipotent.Analysis.GeometricUnitary

/-!
# Geometric unitarity and induction on arbitrary dense second factors

The only change in the hypotheses of the geometric theorems is that
the smooth family no longer requires K-finite vectors.
-/

noncomputable section
namespace BMSZ.Analysis
open RootDensity MeasureTheory CompletedTensor BMSZ.Analysis.Positive

variable {G : Type*} [MeasurableSpace G] {dg : Measure G}
  {a s : Signature} {l : ℕ} {μ : ℝ}
  {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V}
  {p : Seminorm ℂ E} {r : Seminorm ℂ U}

variable [Module ℝ F] [IsScalarTower ℝ ℂ F] [ContinuousSMul ℂ F]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] [ContinuousSMul ℂ V]
  {M : Type*} [TopologicalSpace M] [CompactSpace M]

variable [Group G] {H : Type*} [Group H]
  {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {K : Subgroup G} {π : Action G P} {τ : Action G Q}
  {D : Data dg a.kind a.rank a.dim s.dim μ} {X Z : Type*}
  [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
  [IsTopologicalAddGroup U] [IsTopologicalAddGroup V]
  {J : E →L⋆[ℂ] U} {L : F →L⋆[ℂ] V}

  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [BorelSpace G] [dg.IsHaarMeasure] [dg.IsInvInvariant]
  [CompleteSpace P] [CompleteSpace Q] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {N : Subgroup G} [LocallyCompactSpace N] [MeasurableSpace N] [BorelSpace N]

/-- Theorem 6.15 with a dense subspace satisfying the oscillator
estimates, without any K-finiteness assumption on that subspace. -/
theorem theorem_6_15_smooth (ha : a.kind = s.kind.dual) (R : SmoothFamily D π τ X Z A B J L)
    (hJ : DenseRange J) (hL : DenseRange L)
    (Iwa : ANCoordinates N K) (dn : Measure N) [dn.IsHaarMeasure]
    (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]
    (hx : ∀ g, D.Ξ (D.T.coord g) = Iwa.sphericalFunction dk g)
    (edge : PlaneGeometry a dg)
    (hπ : ∀ z, Continuous fun g ↦ π g z) (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (T : Target H B) (he : ∀ h y, L (T.act h y) = T.dual h (L y))
    (hp : Continuous p) (hr : Continuous r) (hA : CoeffBound A p r (D.U ∘ D.T.coord))
    (m : M → Model l →ₗ[ℝ] Model l) (hm₀ : Continuous fun z : Model l × M ↦ m z.2 z.1)
    (i : F →L[ℝ] Model l) (j : V →L[ℝ] Model l)
    (hB : ∀ g y v, InModel m (i y) (j v) a.kind.mult a.dim s.dim (D.T.coord g) (0 : Coord 0) (B g y v))
    (hm : ∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg) :
    ∃ p' q' c, ∃ I : MatrixIntegral dg A B p' q' c, 0 < c ∧
      (realize I.form (conjMap J L)).ker = I.form.ker ∧
      ∃ H₀ : Form (CompletedTensor E F ⧸ I.form.ker),
        UnitaryForm (fun h ↦ T.onQuotient I h) H₀ ∧
        ∀ x y, H₀ (I.form.ker.mkQ x) (I.form.ker.mkQ y) = I.form y (conjMap J L x) := by
  have : dg.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self dg]
    infer_instance
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology N := Topology.IsInducing.subtypeVal.secondCountableTopology
  have Y : XiFormula dk (fun g ↦ D.Ξ (D.T.coord g)) := by
    rw [funext hx]
    exact Iwa.formula dg dn dk
  have hw := ActualExtension.weak_piece ha D (CHH.weak dg hτ) (edge.weak hτ)
    R.S R.denseS (fun y ↦ R.last y y)
  obtain ⟨p',q',c,hc,⟨I⟩⟩ := D.matrix_of_model hp hr hA m hm₀ i j hB hm
  have hd := conjMap_dense J L hJ hL
  have hpos := R.positive I Y hπ hτ hw
  exact ⟨p',q',c,I,hc,realize_ker I.continuous_form hd hpos,
    onBilinearQuotient I.continuous_form hd hpos,
    unitary_on_bilinear I.continuous_form hd hpos (fun h ↦ T.onTensor E h)
      (fun h ↦ T.onQuotient I h) (T.realize_invariant I J L he) (T.onQuotient_mk I),
    fun _ _ ↦ rfl⟩

/-- The positive form and the new growth estimate for the very same
iteration of the integral lift in the proof of Theorem 10.9. -/
theorem GrowthStep.geometric_10_9_smooth (h : GrowthStep s a μ)
    {Ξ : Coord s.rank → ℝ} (Y : HC s.kind.alpha s.kind.beta (s.kind.nu s.dim) Ξ)
    (t : H → Coord s.rank) (ht : t 1 = 0)
    (R : SmoothFamily D π τ X Z A B J L)
    (hJ : DenseRange J) (hL : DenseRange L)
    (Iwa : ANCoordinates N K) (dn : Measure N) [dn.IsHaarMeasure]
    (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]
    (hx : ∀ g, D.Ξ (D.T.coord g) = Iwa.sphericalFunction dk g)
    (edge : PlaneGeometry a dg)
    (hπ : ∀ z, Continuous fun g ↦ π g z) (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (T : Target H B) (he : ∀ h y, L (T.act h y) = T.dual h (L y))
    (hp : Continuous p) (hr : Continuous r) (hA : CoeffBound A p r (D.U ∘ D.T.coord))
    (m : M → Model l →ₗ[ℝ] Model l) (hm₀ : Continuous fun z : Model l × M ↦ m z.2 z.1)
    (i : F →L[ℝ] Model l) (j : V →L[ℝ] Model l)
    (hB : ∀ h g y z, InModel m (i y) (j z) a.kind.mult s.dim a.dim (t h) (D.T.coord g)
      (B g (T.act h y) z))
    (hm : ∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg) :
    ∃ p' q' c, ∃ I : MatrixIntegral dg A B p' q' c, 0 < c ∧
      (realize I.form (conjMap J L)).ker = I.form.ker ∧
      ∃ H₀ : Form (CompletedTensor E F ⧸ I.form.ker),
        UnitaryForm (fun h ↦ T.onQuotient I h) H₀ ∧
        (∀ x y, H₀ (I.form.ker.mkQ x) (I.form.ker.mkQ y) = I.form y (conjMap J L x)) ∧
        ∃ d : ReducedBound I.form (T.onTensor E) t s.kind.mult
          (a.dim - s.kind.nu s.dim) Ξ, ∀ h z, d.act h z = T.onQuotient I h z := by
  have h₀ (g y v) : InModel m (i y) (j v) a.kind.mult a.dim s.dim (D.T.coord g)
      (0 : Coord 0) (B g y v) := by
    obtain ⟨w,ζ,k,k',hw,hζ,hω⟩ := hB 1 g y v
    rw [ht,GrowthStep.weight_zero] at hw
    rw [map_one] at hω
    exact ⟨w,ζ,k,k',hw,hζ,hω⟩
  obtain ⟨p',q',c,I,hc,hk,H₀,hU,hv⟩ := theorem_6_15_smooth h.margins.1
    R hJ hL Iwa dn dk hx edge hπ hτ T he hp hr hA m hm₀ i j h₀ hm
  exact ⟨p',q',c,I,hc,hk,H₀,hU,hv,h.growth D Y I T t hp hr hA m hm₀ i j hB hm⟩

end BMSZ.Analysis
