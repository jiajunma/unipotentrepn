import CombUnipotent.Theory.OrthogonalPiece
import CombUnipotent.Theory.SectionKernel

/-! # One SO summand fills the restriction when its determinant partner is a different class -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open FinalTwist
open Langlands (pull)
namespace Orthogonal

variable {S : Stage} {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {u : Position C S s z} {a b : T.A} {Y : Action (SpecialGroup S)}

def specialMap (u : Position C S s z) : SpecialGroup S →* T.G s z :=
  u.group.toMonoidHom.comp (SpecialGroup S).subtype

namespace Piece
variable (p : Piece u a Y)

/-- Compare a single nonzero direct summand of the restriction
with a second full class related by the determinant twist. -/
theorem exact (ha : T.Irr s z a) (h : Separated u a b)
    (e : (T.rep s z a).V ≃L[ℂ] (T.rep s z b).V)
    (he : Even u e.toContinuousLinearMap) :
    ∀ x, p.embed (p.project x) = x := by
  let f := e.toContinuousLinearMap.comp (p.embed.comp p.project)
  have hf : Even u f := by
    intro g hg x
    let k : SpecialGroup S := ⟨g,hg⟩
    change e.toContinuousLinearMap (p.embed (p.project (u.action a k.val x))) = _
    rw [p.projection,p.embedding,he _ hg]
    rfl
  have hn : f ≠ 0 := by
    have := p.nonzero
    obtain ⟨x,hx⟩ := exists_ne (0 : Y.V)
    intro hz
    have H := DFunLike.congr_fun hz (p.embed x)
    change e (p.embed (p.project (p.embed x))) = 0 at H
    rw [p.left,← map_zero e,e.injective.eq_iff] at H
    exact hx ((p.left x).symm.trans ((congrArg p.project H).trans (map_zero _)))
  intro x
  apply (hf.odd h).injective hf hn ha
  change e (p.embed (p.project (p.embed (p.project x)))) = _
  rw [p.left]
  rfl

def matchOfPartner (ha : T.Irr s z a) (h : Separated u a b)
    {χ : T.G s z →* ℂ} (hd : ∀ g, χ (u.group g) = S.det g)
    (c : CharacterIso (T.rep s z a) (T.rep s z b) χ) :
    Action.Match (pull (specialMap u) (T.rep s z a)) Y := by
  have he : Even u c.e.toContinuousLinearMap := by
    intro g hg x
    have m := c.comm (u.group g) x
    rw [hd,hg,one_smul] at m
    exact m
  have hq := p.exact ha h c.e he
  let e : (T.rep s z a).V ≃L[ℂ] Y.V :=
    { toLinearEquiv := {
        toLinearMap := p.project.toLinearMap
        invFun := p.embed
        left_inv := hq
        right_inv := p.left }
      continuous_toFun := p.project.continuous
      continuous_invFun := p.embed.continuous }
  exact GoodTower.matchOfEquiv e p.projection

end Piece
end Orthogonal

end BMSZ.Theory
