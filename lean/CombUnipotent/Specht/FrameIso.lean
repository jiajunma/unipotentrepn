import CombUnipotent.Specht.FrameFiber

/-! # Explicit comparison of the transversal model with coinduction -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired
variable {I V W : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Perm I) V)
  (σ : Representation ℂ (Perm I) W)

abbrev Sections := coindV (block (half I)) (promote (fiber ρ σ))

def toSections (F : Paired.model ρ σ) : Sections ρ σ :=
  ⟨fun g ↦ (action ρ σ g F).val 1, by
    intro x g
    dsimp only
    rw [map_mul,mul_apply_eq_comp,action_block]⟩

def ofSections (f : Sections ρ σ) : Paired.model ρ σ :=
  ⟨fun s ↦ f.val (permute s⁻¹),by
    intro s p q
    dsimp only
    rw [mul_inv_rev,inv_both,map_mul,← pure_both,f.prop,fiber_action]
    simp only [parity_permute,one_smul,permute_perm,inv_inv]
    ext v
    simp only [LinearMap.comp_apply,rep_cancel]⟩

theorem of_to (F : Paired.model ρ σ) : ofSections ρ σ (toSections ρ σ F) = F := by
  apply Subtype.ext
  funext s
  change (action ρ σ (permute s⁻¹) F).val 1 = F.val s
  simp [action_eval,Paired.phase]

theorem to_of (f : Sections ρ σ) : toSections ρ σ (ofSections ρ σ f) = f := by
  apply Subtype.ext
  funext g
  obtain ⟨x,hx⟩ := (block_range (half I) (g*(permute g.π)⁻¹)).mpr (by
    intro i
    simp)
  have he : block (half I) x * permute g.π = g := eq_mul_inv_iff_mul_eq.mp hx
  have ht (s : Perm (Doubled I)) :
      (toSections ρ σ (ofSections ρ σ f)).val (permute s) = f.val (permute s) := by
    change (action ρ σ (permute s) (ofSections ρ σ f)).val 1 = _
    simp [action_eval,Paired.phase,ofSections]
  calc
    _ = (toSections ρ σ (ofSections ρ σ f)).val (block (half I) x * permute g.π) := by rw [he]
    _ = f.val (block (half I) x * permute g.π) := by
      rw [(toSections ρ σ (ofSections ρ σ f)).prop,f.prop,ht]
    _ = _ := by rw [he]

def frameIso : (action ρ σ).Equiv (bi (half I) (fiber ρ σ)) where
  toFun := toSections ρ σ
  invFun := ofSections ρ σ
  left_inv := of_to ρ σ
  right_inv := to_of ρ σ
  map_add' F G := by
    refine Subtype.ext (funext fun x ↦ ?_)
    change (action ρ σ x (F+G)).val 1 = _
    rw [map_add]
    rfl
  map_smul' c F := by
    refine Subtype.ext (funext fun x ↦ ?_)
    change (action ρ σ x (c • F)).val 1 = _
    rw [map_smul]
    rfl
  isIntertwining' g := by
    refine LinearMap.ext fun F ↦ Subtype.ext (funext fun x ↦ ?_)
    change (action ρ σ x (action ρ σ g F)).val 1 = (action ρ σ (x*g) F).val 1
    rw [map_mul]
    rfl

end BMSZ.Counting.Wreath
