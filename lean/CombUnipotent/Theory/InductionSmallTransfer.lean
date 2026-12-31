import CombUnipotent.Theory.InductionSmallEvaluation
import CombUnipotent.Theory.ConstantTermStandards

/-! # Construct the bad factor on the wall by a normalized constant term -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation Module CharacterSpace
open scoped TensorProduct
namespace Langlands
variable {P : WallProduct} {s : Standards P}
    {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)]
    {G M J : Type} [Group G] [Group M]

/-- Singular GL coordinates and normalized induction models on evaluated
standard families. Neither an induction operator on singular characters
nor its action on any simple is part of the data. -/
structure SmallStandards (D : LocalData) (s : Standards P) (J M G : Type)
    [Group M] [Group G] where
  ev : s.V →ₗ[ℂ] (J →₀ ℂ)
  onto : Function.Surjective ev
  p : CharacterSpace.Parabolic M G
  registered : p ∈ D.traceModels M G
  src : p.source ∈ D.characters M
  tgt : p.target ∈ D.characters G
  linear : p.source.Block J
  bad : p.target.Block P.U
  models : ∀ i, p.Presentation D linear.π bad.π (ev (s.linear i))
    (P.b.irr.repr (P.b.ev (s.small i)))

namespace SmallStandards
variable (r : SmallStandards D s J M G)

def transfer : (J →₀ ℂ) →ₗ[ℂ] (P.U → ℂ) :=
  P.b.irr.repr.symm.toLinearMap.comp
    (r.bad.expand.leftInverse.comp (r.p.transfer.comp r.linear.expand))

theorem standard (i : s.I) :
    r.transfer (r.ev (s.linear i)) = P.b.ev (s.small i) := by
  have h : r.p.transfer (r.linear.expand (r.ev (s.linear i))) =
      r.bad.expand (P.b.irr.repr (P.b.ev (s.small i))) :=
    (r.models i).transfer_eq r.registered r.src r.tgt
  rw [transfer,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,h,
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (r.bad.injective r.tgt)),
    LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]

def small : SmallEvaluation s where
  X := J →₀ ℂ
  ev := r.ev
  onto := r.onto
  first := r.transfer
  standard := r.standard

theorem first_eq (a : J →₀ ℂ) :
    r.p.transfer (r.linear.expand a) = r.bad.expand (P.b.irr.repr (r.transfer a)) := by
  obtain ⟨v,rfl⟩ := r.onto a
  let lhs := (r.p.transfer.comp r.linear.expand).comp r.ev
  let rhs := r.bad.expand.comp (P.b.irr.repr.toLinearMap.comp (r.transfer.comp r.ev))
  have q : lhs = rhs := by
    apply s.linear.ext
    intro i
    simp only [lhs,rhs,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,r.standard]
    exact (r.models i).transfer_eq r.registered r.src r.tgt
  exact LinearMap.congr_fun q v

end SmallStandards
end Langlands

end BMSZ.Theory
