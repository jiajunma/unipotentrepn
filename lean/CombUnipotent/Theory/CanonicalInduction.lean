import CombUnipotent.Theory.CanonicalSingular
import CombUnipotent.Theory.StandardLabels

/-! # Read the singular Langlands parameter of an actual normalized induction -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace Langlands
open Counting.Continuation Counting.CrossAction Counting.CrossAction.Canonical
open Counting.JInduction Counting.Wreath Module
open scoped TensorProduct

variable {G H I A B C U R S : Type} [Group G] [Group H]
    {G₀ H₀ : Type} [Group G₀] [Group H₀] [Finite G₀] [Finite H₀]
    [Fintype A] [Fintype B] [Fintype C] {m : A × B ↪ C}
    {X : FDRep ℂ G} {Y : FDRep ℂ H} {Z : FDRep ℂ (G × H)}
    {b : Basis A ℂ X.V} {p : Basis B ℂ Y.V} {t : Basis C ℂ Z.V}
    {L : Table A} {M : Table B} {N : Table C}
    (ι : G₀ →* G) (κ : H₀ →* H)
    (s : Evaluation ((realize X).comp ι) A U (U → ℂ))
    (r : Evaluation ((realize Y).comp κ) B R (R → ℂ))
    (q : Evaluation ((realize Z).comp (MonoidHom.prodMap ι κ)) C S (S → ℂ))
    (d : Test I m L M N b s.basal p r.basal t q.basal
      (Wreath.outer (realize X) (realize Y)) (realize Z))
variable {E F : Type} [AddCommGroup E] [Module ℂ E]
    (basis : Basis F ℂ E) (u : F → A) (c : F → B → Comparison C)
    (read : ∀ i j, (c i j).joinedLabel = m (u i,j))

variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)]
    {J B₀ G₁ B₁ G₂ : Type} [Group B₀] [Group G₁] [Group B₁] [Group G₂]
    (e : SmallStandards D (fromRegular ι κ s r q d basis u c read) J B₀ G₁)
    (a : MixedStandards D e.small.extend J B₁ G₂)
    {x : J} {y : R} {w : U} {Y' : Action G₂}
    (small : e.transfer (a.linear x) = s.irr w) (ind : (a.levi (x,y),Y') ∈ a.p.models)

include small ind in
theorem induced_trace :
    a.p.target.trace Y' =
      a.p.target.trace (a.target.π ((stabilized ι κ s r q d).join (w,y))) := by
  let P := stabilized ι κ s r q d
  have h := a.actual ind
  have j : P.wall (e.transfer (a.linear x) ⊗ₜ[ℂ] r.irr y) = P.t.irr (P.join (w,y)) :=
    (congrArg (fun z : U → ℂ ↦ P.wall (z ⊗ₜ[ℂ] r.irr y)) small).trans (P.join_irr w y)
  change a.p.target.trace Y' = a.target.expand
    (P.t.irr.repr (P.wall (e.transfer (a.linear x) ⊗ₜ[ℂ] r.irr y))) at h
  rw [j,Module.Basis.repr_self,a.target.single,one_smul] at h
  exact h

include small ind in
theorem induced_parameter (closed : a.p.target.ClosedUnderSubobjects)
    (reg : GoodCoinvariant.Length a.p.target.category Y') (cw : Y' ∈ a.p.target.cw) :
    Y'.Simple ∧ ∃! z : S, q.lift z = m (s.lift w,r.lift y) ∧
      Nonempty (Action.Match (a.target.π z) Y') := by
  let P := stabilized ι κ s r q d
  have tr := induced_trace ι κ s r q d basis u c read e a small ind
  have h := a.target.of_simple_trace a.tgt closed reg cw (P.join (w,y)) tr
  have eq := lifted_join ι κ s r q d w y
  exact ⟨TypeAPacket.matched_simple h.some (a.target.simple _),
    P.join (w,y),⟨eq,h⟩,fun z hz ↦ q.lift_injective (hz.1.trans eq.symm)⟩

end Langlands

end BMSZ.Theory
