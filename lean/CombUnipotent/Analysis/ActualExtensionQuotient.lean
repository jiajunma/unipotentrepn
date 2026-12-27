import CombUnipotent.Analysis.ActualExtensionPositive
import CombUnipotent.Analysis.PositiveRealIntegral

/-!
# The completed quotient in Theorem 6.15 for genuine signatures
-/

noncomputable section
namespace BMSZ.Analysis.ActualExtension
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

/-- Simultaneous existence of the bilinear integral and the invariant
inner product on its left radical quotient. -/
theorem theorem_6_15 (ha : a.kind = s.kind.dual) (R : SmoothSplit D K π τ X Z A B J L)
    (hJ : DenseRange J) (hL : DenseRange L)
    (chh : CHH88 dg τ W)
    (edge : a.kind = .D → a.p = 1 → a.q = 1 → W)
    (hls : HLS11 dg K π τ D.xi W)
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
  have hw := weak_piece ha D chh edge R.S R.denseS (fun y ↦ R.last y y)
  exact R.from_model_6_15 hJ hL chh (fun _ ↦ hw) hls T he hp hr hA m hm₀ i j hB hm

end BMSZ.Analysis.ActualExtension
