import CombUnipotent.Continuation.TensorWall
import CombUnipotent.JInduction.Passage

/-! # A coherent inclusion descends injectively to the wall -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable {V' W' B B' U U' : Type}
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ G V} {σ : Representation ℂ G V'}

/-- Coinvariants preserve an injection in characteristic zero. -/
theorem map_injective [Finite G] (f : ρ.IntertwiningMap σ) (hf : Function.Injective f) :
    Function.Injective (Coinvariants.map ρ σ f) := by
  obtain ⟨r,hr⟩ := retract f hf
  apply Function.LeftInverse.injective (g := Coinvariants.map σ ρ r)
  intro v
  obtain ⟨x,rfl⟩ := Coinvariants.mk_surjective ρ v
  rw [Coinvariants.map_mk,Coinvariants.map_mk,hr]

namespace Evaluation
variable (e : Evaluation ρ B U W) (d : Evaluation σ B' U' W')
  (f : ρ.IntertwiningMap σ)

def onWall : W →ₗ[ℂ] W' :=
  d.descend.toLinearMap ∘ₗ (Coinvariants.map ρ σ f) ∘ₗ e.descend.symm.toLinearMap

theorem commutes (x : V) : e.onWall d f (e.ev x) = d.ev (f x) := by
  rw [← e.descend_mk, onWall]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,
    Coinvariants.map_mk]
  exact d.descend_mk _

theorem unique : ∃! m : W →ₗ[ℂ] W', ∀ x, m (e.ev x) = d.ev (f x) := by
  refine ⟨e.onWall d f,e.commutes d f,?_⟩
  intro m hm
  ext y
  obtain ⟨x,rfl⟩ := e.onto y
  rw [hm,e.commutes]

theorem onWall_injective [Finite G] (hf : Function.Injective f) :
    Function.Injective (e.onWall d f) :=
  d.descend.injective.comp ((map_injective f hf).comp e.descend.symm.injective)

/-- The second assertion of Proposition 6.16. The map on basal
vectors in Proposition 6.14 is needed only on those surviving evaluation. -/
theorem sends_irr [Finite G] (hf : Function.Injective f)
    (hb : ∀ u, ∃ b, f (e.basal (e.lift u)) = d.basal b) (u : U) :
    ∃ v, e.onWall d f (e.irr u) = d.irr v := by
  obtain ⟨b,he⟩ := hb u
  have hw : e.onWall d f (e.irr u) = d.ev (d.basal b) := by
    rw [← e.hit,e.commutes,he]
  have hn : d.ev (d.basal b) ≠ 0 := by
    rw [← hw]
    exact fun h ↦ e.irr.ne_zero u (e.onWall_injective d f hf (h.trans (map_zero _).symm))
  obtain ⟨v,rfl⟩ := d.survives b hn
  exact ⟨v,hw.trans (d.hit v)⟩

theorem label_injective [Finite G] (hf : Function.Injective f)
    (j : U → U') (hj : ∀ u, e.onWall d f (e.irr u) = d.irr (j u)) :
    Function.Injective j := by
  intro u v h
  apply e.irr.injective
  apply e.onWall_injective d f hf
  rw [hj,hj,h]

end Evaluation

end BMSZ.Counting.Continuation
