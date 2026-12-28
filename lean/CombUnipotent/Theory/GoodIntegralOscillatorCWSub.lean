import CombUnipotent.Theory.GoodIntegralOscillatorCWTwist

/-! # Compact admissibility on products and closed invariant subspaces -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms

namespace CW

variable {R : ClassicalGroup} {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {π : R.G →* (X →L[ℂ] X)} {σ : R.G →* (Y →L[ℂ] Y)}

attribute [local instance] dk_inv
variable (hx : ModuleOf R π) (hy : ModuleOf R σ)

include hy in
theorem Rank.range (h : Rank R σ)
    {κ : R.native.K → ℂ} (hk : Continuous κ) (hf : FiniteKernel κ) :
    ∃ S : Submodule ℂ Y, FiniteDimensional ℂ S ∧
      ∀ y z, (∀ L : Y →L[ℂ] ℂ,
        L z = ∫ k, κ k * L (σ (R.native.K.subtype k)⁻¹ y) ∂R.dk) → z ∈ S := by
  obtain ⟨S,hS,ha⟩ := h κ hk hf
  refine ⟨S,hS,fun y z hz ↦ ?_⟩
  obtain ⟨w,hw,he⟩ := ha y
  have := hy.admits.dual
  have e : w = z :=
    (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun L ↦ (he L).trans (hz L).symm
  exact e ▸ hw

include hx hy in
theorem Rank.pair (a : Rank R π) (b : Rank R σ) : Rank R (product π σ) := by
  intro κ hk hf
  obtain ⟨S,hS,hs⟩ := a.range hx hk hf
  obtain ⟨T,hT,ht⟩ := b.range hy hk hf
  have hf' : FiniteDimensional ℂ (S.prod T) :=
    FiniteDimensional.of_injective (S.prodEquiv T).toLinearMap (S.prodEquiv T).injective
  refine ⟨S.prod T,hf',fun x ↦ ?_⟩
  obtain ⟨v,hv⟩ := (hx.pair hy).accepts κ hk x
  refine ⟨v,Submodule.mem_prod.mpr ⟨hs x.1 _ ?_,ht x.2 _ ?_⟩,hv⟩
  · exact fun L ↦ hv (L.comp (ContinuousLinearMap.fst ℂ X Y))
  exact fun L ↦ hv (L.comp (ContinuousLinearMap.snd ℂ X Y))

include hx in
theorem Rank.sub (a : Rank R π) (N : Submodule ℂ X)
    (hc : IsClosed (N : Set X)) (hn : ∀ g x, x ∈ N → π g x ∈ N) :
    Rank R (restricted π N hn) := by
  intro κ hk hf
  obtain ⟨S,hS,hs⟩ := a.range hx hk hf
  let T := S.comap N.subtype
  let j : T →ₗ[ℂ] S := N.subtype.restrict (fun _ h ↦ h)
  have hj : Function.Injective j :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun y : S ↦ y.val) h))
  refine ⟨T,FiniteDimensional.of_injective j hj,fun x ↦ ?_⟩
  obtain ⟨v,hv⟩ := (hx.sub N hc hn).accepts κ hk x
  exact ⟨v,hs x.val v.val (fun L ↦ hv (L.comp N.subtypeL)),hv⟩

end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
