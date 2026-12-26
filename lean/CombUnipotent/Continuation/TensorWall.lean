import CombUnipotent.Continuation.Evaluation
import CombUnipotent.Specht.Outer

/-! # Tensor products of the evaluation maps in Proposition 6.16 -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable {V' W' B B' U U' : Type}
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ G V} {σ : Representation ℂ H V'}

namespace Evaluation

theorem action_tmul (g : G) (h : H) (x : V) (y : V') :
    outer ρ σ (g,h) (x ⊗ₜ[ℂ] y) = (ρ g x) ⊗ₜ[ℂ] (σ h y) :=
  TensorProduct.map_tmul _ _ _ _

def tensor (e : Evaluation ρ B U W) (d : Evaluation σ B' U' W') :
    Evaluation (outer ρ σ) (B × B') (U × U') (W ⊗[ℂ] W') where
  ev := TensorProduct.map e.ev d.ev
  basal := e.basal.tensorProduct d.basal
  irr := e.irr.tensorProduct d.irr
  lift u := (e.lift u.1,d.lift u.2)
  hit := by
    rintro ⟨u,v⟩
    rw [Basis.tensorProduct_apply, TensorProduct.map_tmul, e.hit,d.hit,Basis.tensorProduct_apply]
  survives := by
    rintro ⟨b,c⟩ hn
    rw [Basis.tensorProduct_apply,TensorProduct.map_tmul] at hn
    obtain ⟨u,rfl⟩ := e.survives b (fun he ↦ hn (by rw [he,TensorProduct.zero_tmul]))
    obtain ⟨v,rfl⟩ := d.survives c (fun he ↦ hn (by rw [he,TensorProduct.tmul_zero]))
    exact ⟨(u,v),rfl⟩
  wall := by
    rintro ⟨b,c⟩ hz
    rw [Basis.tensorProduct_apply, TensorProduct.map_tmul] at hz
    rw [Basis.tensorProduct_apply]
    by_cases h : e.ev (e.basal b) = 0
    · obtain ⟨g,hg⟩ := e.wall b h
      exact ⟨(g,1),by rw [action_tmul,hg,map_one,TensorProduct.neg_tmul]; rfl⟩
    by_cases k : d.ev (d.basal c) = 0
    · obtain ⟨g,hg⟩ := d.wall c k
      exact ⟨(1,g),by rw [action_tmul,hg,map_one,TensorProduct.tmul_neg]; rfl⟩
    obtain ⟨u,rfl⟩ := e.survives b h
    obtain ⟨v,rfl⟩ := d.survives c k
    rw [e.hit,d.hit,← Basis.tensorProduct_apply] at hz
    exact ((e.irr.tensorProduct d.irr).ne_zero _ hz).elim
  fixed := by
    rintro ⟨g,h⟩
    refine TensorProduct.ext' fun x y ↦ ?_
    rw [LinearMap.comp_apply,action_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul]
    exact congrArg₂ (TensorProduct.tmul ℂ)
      (LinearMap.congr_fun (e.fixed g) x) (LinearMap.congr_fun (d.fixed h) y)

end Evaluation

end BMSZ.Counting.Continuation
