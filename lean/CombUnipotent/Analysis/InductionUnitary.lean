import CombUnipotent.Analysis.InductionGrowth

/-! # The analytic induction step of Theorem 10.9 -/

noncomputable section
namespace BMSZ.Analysis.GrowthStep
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
  {J : E →L⋆[ℂ] U} {L : F →L⋆[ℂ] V} {W : Prop}

/-- All extra numerical fields in the positivity input follow from
the row data in this application. -/
def data (h : GrowthStep s a μ)
    (Ξ U J : Coord a.rank → ℝ) (T : Cartan dg J)
    (Y : Density a.kind.alpha a.kind.beta (a.kind.nu a.dim) J)
    (hc : HC a.kind.alpha a.kind.beta (a.kind.nu a.dim) Ξ) (hu : IsBounded a.kind.mult μ Ξ U)
    (hm : Measurable fun g ↦ (Ξ (T.coord g) : ℂ)) : Data dg a.kind a.rank a.dim s.dim μ :=
  ⟨a.rank_bound,h.margins.2.2.1,h.margins.2.2.2.1,Ξ,U,J,T,Y,hc,hu,hm⟩

theorem weight_zero {n m : ℕ} (c N N' : ℝ) (r : Coord m) :
    weightSum c N N' (0 : Coord n) r = weightSum c N' N r (0 : Coord 0) := by
  have h := weightSum_joint c N N' (0 : Coord n) r
  have h' := weightSum_joint c N' N r (0 : Coord 0)
  have he : joint (c / 2) (c ^ 2) N N' (0 : Coord n) r =
      joint (c / 2) (c ^ 2) N' N r (0 : Coord 0) := by simp [joint,mixed,mass]
  linarith

/-- A single model of the translated oscillator gives both conclusions
on the same radical quotient with the very same target action. -/
theorem analytic_10_9 (h : GrowthStep s a μ)
    {Ξ : Coord s.rank → ℝ} (Y : HC s.kind.alpha s.kind.beta (s.kind.nu s.dim) Ξ)
    (t : H → Coord s.rank) (ht : t 1 = 0)
    (R : SmoothSplit D K π τ X Z A B J L)
    (hJ : DenseRange J) (hL : DenseRange L)
    (chh : CHH88 dg τ W)
    (edge : a.kind = .D → a.p = 1 → a.q = 1 → W)
    (hls : HLS11 dg K π τ D.xi W)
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
    rw [ht,weight_zero] at hw
    rw [map_one] at hω
    exact ⟨w,ζ,k,k',hw,hζ,hω⟩
  obtain ⟨p',q',c,I,hc,hk,H₀,hU,hv⟩ := ActualExtension.theorem_6_15 h.margins.1
    R hJ hL chh edge hls T he hp hr hA m hm₀ i j h₀ hm
  exact ⟨p',q',c,I,hc,hk,H₀,hU,hv,h.growth D Y I T t hp hr hA m hm₀ i j hB hm⟩

end BMSZ.Analysis.GrowthStep
