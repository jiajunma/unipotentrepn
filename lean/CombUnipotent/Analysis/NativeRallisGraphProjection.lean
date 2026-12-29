import CombUnipotent.Analysis.NativeRallisDenseGraph
import CombUnipotent.Analysis.NativeRallisStrict

/-! # From closed coordinate projections to an equivariant topological isomorphism -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.Ordinary.Hecke
open Analysis.QuotientDual Analysis.SectionTen.InductionStep
open InducedUnitary (operators)
open scoped Classical

variable {G : Type} [Group G] {A B : Theory.Action G}
    {N : Submodule ℂ (A.V × B.V)}

namespace CommonGraph
open ClassicalGroup.RallisRange

variable (p : CommonGraph A B N)
include p

theorem first_injective : Function.Injective (fun v : N ↦ v.val.1) := by
  intro x y he
  apply Subtype.ext
  apply Prod.ext he
  have hh : (0,x.val.2-y.val.2) ∈ N := by
    change x.val.1 = y.val.1 at he
    have ht : (x.val.1-y.val.1,x.val.2-y.val.2) ∈ N := N.sub_mem x.prop y.prop
    rwa [he,sub_self] at ht
  exact sub_eq_zero.mp (p.snd _ hh)

theorem second_injective : Function.Injective (fun v : N ↦ v.val.2) := by
  intro x y he
  apply Subtype.ext
  refine Prod.ext ?_ he
  have hh : (x.val.1-y.val.1,0) ∈ N := by
    change x.val.2 = y.val.2 at he
    have ht : (x.val.1-y.val.1,x.val.2-y.val.2) ∈ N := N.sub_mem x.prop y.prop
    rwa [he,sub_self] at ht
  exact sub_eq_zero.mp (p.fst _ hh)

theorem match_of_closed (fa : Frechet A.V) (fb : Frechet B.V)
    (sa : A.Simple) (sb : B.Simple)
    (ha : IsClosed (Prod.fst '' (N : Set (A.V × B.V))))
    (hb : IsClosed (Prod.snd '' (N : Set (A.V × B.V)))) :
    Nonempty (Theory.Action.Match A B) := by
  let u := (ContinuousLinearMap.fst ℂ A.V B.V).comp N.subtypeL
  let v := (ContinuousLinearMap.snd ℂ A.V B.V).comp N.subtypeL
  have hu : Function.Surjective u := by
    intro x
    obtain ⟨z,hz,h⟩ := (ha.closure_eq ▸ p.left_dense sa x :
      x ∈ Prod.fst '' (N : Set (A.V × B.V)))
    exact ⟨⟨z,hz⟩,h⟩
  have hv : Function.Surjective v := by
    intro y
    obtain ⟨z,hz,h⟩ := (hb.closure_eq ▸ p.right_dense sb y :
      y ∈ Prod.snd '' (N : Set (A.V × B.V)))
    exact ⟨⟨z,hz⟩,h⟩
  have fn := (fa.pair fb).sub N p.closed
  obtain ⟨i,hi⟩ := topological fn fa u ⟨p.first_injective,hu⟩
  obtain ⟨j,hj⟩ := topological fn fb v ⟨p.second_injective,hv⟩
  let e := i.symm.trans j
  refine ⟨⟨e.toContinuousLinearMap,?_,e.toHomeomorph.isEmbedding,e.surjective⟩⟩
  intro g x
  obtain ⟨z,rfl⟩ := i.surjective x
  have h (w : N) : e (i w) = j w := by simp [e]
  have fi (w : N) : i w = w.val.1 := DFunLike.congr_fun hi w
  have fj (w : N) : j w = w.val.2 := DFunLike.congr_fun hj w
  let a : N := ⟨(A.act g z.val.1,B.act g z.val.2),p.stable g _ _ z.prop⟩
  change e (A.act g (i z)) = B.act g (e (i z))
  rw [h,fj,fi,← show i a = A.act g z.val.1 from fi a,h,fj]

end CommonGraph
end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.Ordinary.Hecke
