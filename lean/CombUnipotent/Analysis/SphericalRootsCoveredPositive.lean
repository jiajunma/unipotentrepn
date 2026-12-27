import CombUnipotent.Analysis.SphericalRootsControl

/-! # The positive quotient and preservation of growth on compact covers -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]
  {V₀ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [FiniteDimensional ℂ V₀]
  {C : ClassicalSpace V₀} {M : C.MatrixModel H} {a s : Signature} {μ : ℝ}

namespace Native
open Polar.Lie

namespace Extension
variable [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  (D : Extension G M a) (L : Control a s μ)

open CompletedTensor
variable [T2Space G] [SecondCountableTopology G]
  {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V}
  {p : Seminorm ℂ E} {r : Seminorm ℂ U}
  [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
  [IsTopologicalAddGroup U] [IsTopologicalAddGroup V]
  [Module ℝ F] [IsScalarTower ℝ ℂ F] [ContinuousSMul ℂ F]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] [ContinuousSMul ℂ V]
  {J : E →L⋆[ℂ] U} {W : F →L⋆[ℂ] V}
  {O : Type*} [TopologicalSpace O] [CompactSpace O] {l : ℕ}
  {G' : Type*} [Group G']
  {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace P] [CompleteSpace Q]
  {π : Action G P} {τ : Action G Q} {X Z : Type*}
  (R : SmoothFamily (D.data L dg) π τ X Z A B J W)
  (hJ : DenseRange J) (hW : DenseRange W)
  (hπ : ∀ z, Continuous fun g ↦ π g z) (hτ : ∀ z, Continuous fun g ↦ τ g z)
  (T : Target G' B) (he : ∀ h y, W (T.act h y) = T.dual h (W y))
  (hp : Continuous p) (hr : Continuous r) (hA : CoeffBound A p r (L.U ∘ D.coord))
  (m : O → Analysis.Model l →ₗ[ℝ] Analysis.Model l)
  (hm : Continuous fun z : Analysis.Model l × O ↦ m z.2 z.1)
  (i : F →L[ℝ] Analysis.Model l) (j : V →L[ℝ] Analysis.Model l)

include R hJ hW hπ hτ he hp hr hA hm

theorem theorem_6_15 (hB : ∀ g y v, InModel m (i y) (j v) a.kind.mult a.dim s.dim
    (D.coord g) (0 : Coord 0) (B g y v)) :
    ∃ p' q' c, ∃ I : MatrixIntegral dg A B p' q' c, 0 < c ∧
      (realize I.form (conjMap J W)).ker = I.form.ker ∧
      ∃ H₀ : Form (CompletedTensor E F ⧸ I.form.ker),
        UnitaryForm (fun h ↦ T.onQuotient I h) H₀ ∧
        ∀ x y, H₀ (I.form.ker.mkQ x) (I.form.ker.mkQ y) = I.form y (conjMap J W x) := by
  have := D.localG
  have := D.inv dg
  have := D.compact
  have hw := D.weak L hτ R.S R.denseS (fun y ↦ R.last y y)
  have hmeas := R.measurable_of_model hJ hW hp hr hA m hm i j hB
  obtain ⟨p',q',c,hc,⟨I⟩⟩ := (D.data L dg).matrix_of_model hp hr hA m hm i j hB hmeas
  have hd := conjMap_dense J W hJ hW
  have hpos := R.positive I (D.xi L) hπ hτ hw
  exact ⟨p',q',c,I,hc,realize_ker I.continuous_form hd hpos,
    onBilinearQuotient I.continuous_form hd hpos,
    unitary_on_bilinear I.continuous_form hd hpos (fun h ↦ T.onTensor E h)
      (fun h ↦ T.onQuotient I h) (T.realize_invariant I J W he) (T.onQuotient_mk I),
    fun _ _ ↦ rfl⟩

variable {H' : Type*} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
  [T2Space H'] [MeasurableSpace H'] [BorelSpace H']
  {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  {C' : ClassicalSpace V₁} {M' : C'.MatrixModel H'}
  [TopologicalSpace G']

/-- The growth estimate uses the profile of the actual target and
the same quotient that carries the invariant positive form. -/
theorem theorem_10_9 (step : GrowthStep s a μ) (D' : Extension G' M' s)
    (hB : ∀ h g y v, InModel m (i y) (j v) a.kind.mult s.dim a.dim (D'.coord h) (D.coord g)
      (B g (T.act h y) v)) :
    ∃ p' q' c, ∃ I : MatrixIntegral dg A B p' q' c, 0 < c ∧
      (realize I.form (conjMap J W)).ker = I.form.ker ∧
      ∃ H₀ : Form (CompletedTensor E F ⧸ I.form.ker),
        UnitaryForm (fun h ↦ T.onQuotient I h) H₀ ∧
        (∀ x y, H₀ (I.form.ker.mkQ x) (I.form.ker.mkQ y) = I.form y (conjMap J W x)) ∧
        ∃ d : ReducedBound I.form (T.onTensor E) D'.coord s.kind.mult (a.dim - s.kind.nu s.dim)
          D'.profile, ∀ h z, d.act h z = T.onQuotient I h z := by
  have h₀ (g y v) : InModel m (i y) (j v) a.kind.mult a.dim s.dim (D.coord g)
      (0 : Coord 0) (B g y v) := by
    obtain ⟨w,ζ,k,k',hw,hζ,hω⟩ := hB 1 g y v
    rw [D'.origin,GrowthStep.weight_zero] at hw
    rw [map_one] at hω
    exact ⟨w,ζ,k,k',hw,hζ,hω⟩
  obtain ⟨p',q',c,I,hc,hk,H₀,hU,hv⟩ :=
    D.theorem_6_15 L R hJ hW hπ hτ T he hp hr hA m hm i j h₀
  have hmeas := R.measurable_of_model hJ hW hp hr hA m hm i j h₀
  exact ⟨p',q',c,I,hc,hk,H₀,hU,hv,step.growth (D.data L dg) D'.hc I T D'.coord
    hp hr hA m hm i j hB hmeas⟩

end Extension
end Native
end BMSZ.Analysis.Positive.ClassicalRoots
