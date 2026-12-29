import CombUnipotent.Analysis.ThetaScalarMatrix

/-!
# The two vacuum spans for the normalized Schwartz model

Use one polarized coordinate chart and the same embedding for both
orders. The polynomial multiplication symbols come from opposite factors.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Module BMSZ.Orbit BMSZ.ClassicalSpace Symplectic Heisenberg
open BMSZ.Analysis.SectionTen.Moment Cycle.Stabilizer.FamilyBounds
open OrbitFibre OrbitFibre.Polarized Fock.Schrodinger VacuumCriterion

attribute [local instance] dk_compact dk_count dk_right dk_inv dk_finite dk_open Two.model_poly

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

section Chart
variable {ι : Type} [Fintype ι] {xs : DualPart}
  [Algebra (Poly A.V) (MvPolynomial ι ℂ)] [Algebra (Poly S.V) (MvPolynomial ι ℂ)]
  {aa : GroupOf A → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {bb : TargetMove (Poly A.V) (Poly S.V) (GroupOf S) aa}
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}

theorem polarized_spans (c : Polarized S.space A.space xs α β)
    (U : PolynomialActions (src S A) (tgt S A) β aa bb) :
    Spans P.compactSource P.sourceCharacter P.targetOperators (Vacuum.vector P.dim) ∧
    Spans P.compactTarget P.targetCharacter P.sourceOperators (Vacuum.vector P.dim) := by
  let C := PolynomialActions.chart c
  have hk := agreement P.target.standard.line P.source.standard.line P.normalized
  have hfA : Finite ↥(show A.G →* A.space.realGroup from A.native.defining.data.rep).ker :=
    A.native.finite_defining P.source.finite
  have hfS : Finite ↥(show S.G →* S.space.realGroup from S.native.defining.data.rep).ker :=
    S.native.finite_defining P.target.finite
  obtain ⟨R⟩ := Fock.Oscillator.exists_oscillator C
  obtain ⟨φ,hi,hd,h1,hφ⟩ := embedding P.model.basis R c.injective c.onto
  obtain ⟨a,ha,he⟩ := polarized_retraction C c.onto
  constructor
  · have h : Pulls P.sourceVariables β P.compactSource P.sourceCharacter φ := by
      intro k
      obtain ⟨t,ht,hu⟩ := U.source (compact P.source.standard.line k)
      exact ⟨t,_,ht,hu,U.linearize_source c.injective c.onto h1 hφ P.model.implements
        (hk.src k) (hk.src_vac k)⟩
    intro L hL hv hχ hs
    refine h.exhaust A.dk P.continuous_sourceCharacter P.sourceStrong hi hd
      (S.space.postHowe_invariants A.space C.dual) P.sourceVariables_cover ha ?_
      (Fock.quadratic_degree β α) (source_symbols C) hL (h1.symm ▸ hv) hχ ?_
    · rintro _ ⟨k,rfl⟩ f
      exact he 1 S.space.complexK.one_mem k.val ⟨k.prop.1.1,k.prop.2⟩ f
    exact target_step hL hs C c.onto hφ c.target_map
      (WeylAlong.target_axes (P := S.space) (σ := S.native.defining.data.rep)
        R c.injective c.onto P.model.implements (S.native.axes P.target.finite))
  have h : Pulls P.targetVariables β P.compactTarget P.targetCharacter φ := by
    intro k
    obtain ⟨t,ht,hu⟩ := U.target (compact P.target.standard.line k)
    exact ⟨t,_,ht,hu,U.linearize_target c.injective c.onto h1 hφ P.model.implements
      (Fock.of_pullback α β c.source_map) (hk.tgt k) (hk.tgt_vac k)⟩
  intro L hL hv hχ hs
  refine h.exhaust S.dk P.continuous_targetCharacter P.targetStrong hi hd
    (S.space.preHowe_invariants A.space C.dual) P.targetVariables_cover ha ?_
    (Fock.quadratic_degree α β) (target_symbols C) hL (h1.symm ▸ hv) hχ ?_
  · rintro _ ⟨k,rfl⟩ f
    exact he k.val ⟨k.prop.1.1,k.prop.2⟩ 1 A.space.complexK.one_mem f
  exact source_step hL hs C c.onto hφ c.source_map
    (WeylAlong.source_axes (Q := A.space) (η := A.native.defining.data.rep)
      R c.injective c.onto P.model.implements (A.native.axes P.source.finite))

end Chart

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
