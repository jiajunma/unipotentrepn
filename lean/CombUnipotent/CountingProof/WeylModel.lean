import CombUnipotent.CountingProof.Transversal
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The signed Weyl representation for two factors of equal size -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm

variable {I : Type*} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (Perm I) V}
  {σ : Representation ℂ (Perm I) W}
open LinearMap Representation

abbrev Frames (I V W : Type*) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :=
  Perm (Doubled I) → (V →ₗ[ℂ] W)

/-- Ordered frames for the bipartition model. The fibre over a choice
of the first half is Hom(V,W), with the contragredient on V. -/
def model (ρ : Representation ℂ (Perm I) V) (σ : Representation ℂ (Perm I) W) :
    Submodule ℂ (Frames I V W) where
  carrier := {F | ∀ s p q, σ q ∘ₗ F (s * both p q) = F s ∘ₗ ρ p}
  zero_mem' := by simp
  add_mem' {F G} h k := by
    intro s p q
    simp only [Pi.add_apply,comp_add,add_comp,h s p q,k s p q]
  smul_mem' a F h := by
    intro s p q
    simp only [Pi.smul_apply,comp_smul,smul_comp,h s p q]

theorem frame (F : model ρ σ) (s : Perm (Doubled I)) (p q : Perm I) (x : V) :
    σ q (F.val (s * both p q) x) = F.val s (ρ p x) := LinearMap.congr_fun (F.prop s p q) x

theorem rep_cancel {G : Type*} [Group G] (r : Representation ℂ G V) (g : G) (v : V) :
    r g (r g⁻¹ v) = v := by
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
  rfl

theorem rep_cancel' {G : Type*} [Group G] (r : Representation ℂ G V) (g : G) (v : V) :
    r g⁻¹ (r g v) = v := by
  simpa only [inv_inv] using rep_cancel r g⁻¹ v

theorem frame_eq (F : model ρ σ) (s : Perm (Doubled I)) (p q : Perm I) :
    F.val (s * both p q) = σ q⁻¹ ∘ₗ F.val s ∘ₗ ρ p := by
  apply LinearMap.ext
  intro x
  rw [comp_apply,comp_apply,← frame,rep_cancel']

variable [Fintype I]

def action (ρ : Representation ℂ (Perm I) V) (σ : Representation ℂ (Perm I) W) :
    Representation ℂ (SignedPerm (Doubled I)) (model ρ σ) where
  toFun g := {
    toFun F := ⟨fun s ↦ phase g (g.π⁻¹ * s) • F.val (g.π⁻¹ * s),by
      intro s p q
      dsimp only
      rw [← mul_assoc,phase_both,comp_smul,smul_comp,F.prop]⟩
    map_add' F G := Subtype.ext (funext fun s ↦ smul_add _ _ _)
    map_smul' a F := Subtype.ext (funext fun s ↦ smul_comm _ a _) }
  map_one' := by
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    funext s
    change phase 1 ((1 : SignedPerm (Doubled I)).π⁻¹ * s) • F.val _ = F.val s
    simp [phase]
  map_mul' g h := by
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    funext s
    change phase (g*h) ((g*h).π⁻¹ * s) • F.val ((g*h).π⁻¹ * s) =
      phase g (g.π⁻¹*s) • phase h (h.π⁻¹*(g.π⁻¹*s)) • F.val (h.π⁻¹*(g.π⁻¹*s))
    rw [phase_mul,mul_perm,mul_inv_rev,mul_assoc,mul_inv_cancel_left,mul_smul]

theorem action_eval (g : SignedPerm (Doubled I)) (F : model ρ σ) (s : Perm (Doubled I)) :
    ((action ρ σ g) F).val s = phase g (g.π⁻¹*s) • F.val (g.π⁻¹*s) := rfl

theorem action_at (g : SignedPerm (Doubled I)) (F : model ρ σ) (s : Perm (Doubled I)) :
    ((action ρ σ g) F).val (g.π*s) = phase g s • F.val s := by
  rw [action_eval,inv_mul_cancel_left]

/-- The eta-isotypic space for the restriction to H. -/
def etaSpace (ρ : Representation ℂ (Perm I) V) (σ : Representation ℂ (Perm I) W) :
    Submodule ℂ (model ρ σ) where
  carrier := {F | ∀ g : H I, action ρ σ g.val F = eta g • F}
  zero_mem' := by simp
  add_mem' {F G} h k := by intro g; rw [map_add,h g,k g,smul_add]
  smul_mem' a F h := by intro g; rw [map_smul,h g,smul_comm]

theorem eta_iff {F : model ρ σ} :
    F ∈ etaSpace ρ σ ↔ ∀ (g : H I) (s : Perm (Doubled I)),
      phase g.val s • F.val s = eta g • F.val (g.val.π*s) := by
  constructor
  · intro h g s
    rw [← action_at,h g]
    rfl
  intro h g
  apply Subtype.ext
  funext t
  obtain ⟨s,rfl⟩ := (Equiv.mulLeft g.val.π).surjective t
  exact (action_at g.val F s).trans (h g s)

end BMSZ.Counting.Paired
