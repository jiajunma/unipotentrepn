import CombUnipotent.Analysis.NativeRallisDenseGraph

/-! # Presenting a closed subquotient by a module in the original family -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two Analysis.StarExact
open Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis.CW.Images.Ordinary
open WavefrontRow.Incidence.Germs.Column
open InducedUnitary (operators)
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {R : ClassicalGroup} {A B : Theory.Action R.G}

namespace Hecke



/-- Closed subspaces and products are already operations on the basic
family. A single final quotient suffices for any object. -/
theorem module_cover (a : Object R A) :
    ∃ C : Theory.Action R.G, ModuleOf R (operators C) ∧
      ∃ f : C.V →L[ℂ] A.V, C.Intertwines A f ∧ Function.Surjective f := by
  induction a with
  | base X hx =>
    exact ⟨X,hx,.id ℂ _,fun _ _ ↦ rfl,Function.surjective_id⟩
  | @sub X _ N hc hs ih =>
    obtain ⟨C,hC,f,e,hf⟩ := ih
    let M := N.comap f.toLinearMap
    have hm : IsClosed (M : Set C.V) := hc.preimage f.continuous
    have hM : Stable C M := by
      intro g x hx
      change f (C.act g x) ∈ N
      rw [e]
      exact hs _ _ hx
    let u := (f.comp M.subtypeL).codRestrict N (fun x ↦ x.prop)
    refine ⟨cut C M hM,hC.sub M hm hM,u,fun g x ↦ Subtype.ext (e g x.val),?_⟩
    intro y
    obtain ⟨x,hx⟩ := hf y.val
    exact ⟨⟨x,show f x ∈ N from hx.symm ▸ y.prop⟩,Subtype.ext hx⟩
  | @quotient X _ N hc hs ih =>
    obtain ⟨C,hC,f,e,hf⟩ := ih
    exact ⟨C,hC,N.mkQL.comp f,fun g x ↦ congrArg N.mkQ (e g x),N.mkQ_surjective.comp hf⟩

theorem relation_cover (a : Object R A) (b : Object R B)
    {N : Submodule ℂ (A.V × B.V)} (p : CommonGraph A B N) :
    ∃ C : Theory.Action R.G, ModuleOf R (operators C) ∧
      ∃ f : C.V →L[ℂ] A.V, ∃ g : C.V →L[ℂ] B.V,
        C.Intertwines A f ∧ C.Intertwines B g ∧ Set.range (f.prod g) = N := by
  obtain ⟨X,hX,u,eu,hu⟩ := module_cover a
  obtain ⟨Y,hY,v,ev,hv⟩ := module_cover b
  let W := WavefrontRow.Incidence.Germs.action (product (operators X) (operators Y))
  let F := u.prodMap v
  let M := N.comap F.toLinearMap
  have hc : IsClosed (M : Set (X.V × Y.V)) := p.closed.preimage F.continuous
  have hs : Stable W M := by
    intro t z hz
    change (u (X.act t z.1),v (Y.act t z.2)) ∈ N
    rw [eu,ev]
    exact p.stable _ _ _ hz
  let f := (ContinuousLinearMap.fst ℂ A.V B.V).comp (F.comp M.subtypeL)
  let g := (ContinuousLinearMap.snd ℂ A.V B.V).comp (F.comp M.subtypeL)
  refine ⟨cut W M hs,(hX.pair hY).sub M hc hs,f,g,
    fun t z ↦ eu t z.val.1,fun t z ↦ ev t z.val.2,?_⟩
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact x.prop
  intro hz
  obtain ⟨x,hx⟩ := hu z.1
  obtain ⟨y,hy⟩ := hv z.2
  have hxy : F (x,y) = z := Prod.ext hx hy
  exact ⟨⟨(x,y),show F (x,y) ∈ N from hxy.symm ▸ hz⟩,hxy⟩

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
