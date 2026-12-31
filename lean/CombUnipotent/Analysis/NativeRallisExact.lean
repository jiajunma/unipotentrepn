import CombUnipotent.Analysis.NativeRallisStrict

/-!
# The particular smaller family in JAMS 7.9(d)

The upper embedding can be fixed first, independently of the lower projection.
We keep that embedding and the smaller diagrams throughout the construction.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable (P : SiegelProblem) (hc : P.s = .Cstar)
  {L : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn L)]
  (r : Ordinary.characters P.R ∈ L.characters P.R.G)

include r in
theorem exact_upper (u : ∀ i, Copy P.factors i) :
    let Z := LowerFamily.Z P hc
    let f := SiegelResidual.upper P.factors u
    IsClosedEmbedding f ∧
    ∃ p : (SiegelResidual.factor P.factors).X →L[ℂ] (∀ j, Z.space j),
      Function.Surjective p ∧ IsOpenMap p ∧ p.ker = f.range ∧
      (∀ g w, p ((SiegelResidual.factor P.factors).τ g w) = Z.action g (p w)) ∧
      ∃ e : ((SiegelResidual.factor P.factors).X ⧸ f.range) ≃L[ℂ] (∀ j, Z.space j),
        ∀ w, e (f.range.mkQ w) = p w := by
  intro Z f
  have h := smaller P hc
  have hm := LowerFamily.matched P hc
  have hi := (SiegelResidual.first_injective P.factors hc).comp (Exact.joint_injective P u)
  have hf := SiegelResidual.upper_equivariant P.factors u
  have hd := SiegelResidual.closed_upper P.factors (Ordinary.closed_upper P r) f hf
  have a := (CW.upper_module P.family).frechet
  have b := (CW.factor_module P.factors).frechet
  have t := (CW.lower_module Z).frechet
  refine ⟨.of_continuous_injective_isClosedMap f.continuous hi
    (CW.Images.Sharp.closed_map f hi a b hd),?_⟩
  obtain ⟨_,⟨B⟩⟩ := Directional.reciprocal_exists (SiegelResidual.chart P.factors)
    (P.factors.natural _).continuous
  let v := fun j ↦ Classical.choice
    (SiegelResidual.image P.factors Z B j (SiegelBoundary.lower P hc Z))
  let c := fun j ↦ LowerFamily.finite_dual P hc j h
  let l := fun j ↦ Classical.choice
    (Ordinary.projection P r hc h j B (v (SiegelResidual.reverse j)))
  let p := SiegelResidual.quotient P.factors Z B c v l
  have hp := Ordinary.onto P Z B v c l r hc hm (LowerFamily.simple_of_tests P hc h)
  have hk : p.ker = f.range := by
    unfold p
    rw [Exact.kernel P Z B v c l,Exact.ann_exact P Z B v hc hm u]
    exact le_antisymm (Submodule.topologicalClosure_minimal _ le_rfl hd)
      (Submodule.le_topologicalClosure _)
  exact ⟨p,hp,open_map b t p hp,hk,SiegelResidual.equivariant _ _ _ _ _ _,quotient b t p hp _ hk⟩

include r in
theorem lemma_7_9_d : Strict P (LowerFamily.Z P hc) := by
  let u := fun i ↦ Classical.choice (copy P.factors i (SiegelBoundary.upper P))
  obtain ⟨hf,p,hp,ho,hk,he,hq⟩ := exact_upper P hc r u
  exact ⟨_,p,hf,SiegelResidual.upper_equivariant P.factors u,hp,ho,hk,he,hq⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
