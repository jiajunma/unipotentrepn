import CombUnipotent.Specht.FourierSigns

/-! # Localizing a sign character at its stabilizer -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm
variable {I : Type}

def Central {G : Type} [Group G] (f : G → ℂ) : Prop := ∀ g h, f (h*g*h⁻¹) = f g

def Fixes (m : I → Bool) (p : Perm I) : Prop := ∀ x, m (p x) = m x

theorem fixes_symm (m : I → Bool) (p : Perm I) : Fixes m p.symm ↔ Fixes m p := by
  constructor
  · intro h i; simpa using (h (p i)).symm
  · intro h i; simpa using (h (p.symm i)).symm

/-- The conjugating sign can be chosen separately for each permutation. -/
def witness (m : I → Bool) (p : Perm I) : SignedPerm I :=
  if h : ∃ i, m (p.symm i) ≠ m i then SignedPerm.flip h.choose else 1

@[simp] theorem witness_perm (m : I → Bool) (p : Perm I) : (witness m p).π = 1 := by
  unfold witness; split <;> rfl

theorem witness_inv (m : I → Bool) (p : Perm I) : (witness m p)⁻¹ = witness m p := by
  refine SignedPerm.ext (by simp) (funext fun i ↦ ?_)
  rw [inv_sign,witness_perm]; simp

def toggle (m : I → Bool) (g : SignedPerm I) : SignedPerm I :=
  witness m g.π * g * (witness m g.π)⁻¹

@[simp] theorem toggle_perm (m : I → Bool) (g : SignedPerm I) :
    (toggle m g).π = g.π := by simp [toggle]

theorem toggle_twice (m : I → Bool) (g : SignedPerm I) : toggle m (toggle m g) = g := by
  rw [toggle,toggle_perm,toggle,witness_inv]
  have he : witness m g.π * witness m g.π = 1 := by
    simpa only [witness_inv] using inv_mul_cancel (witness m g.π)
  rw [← mul_assoc,← mul_assoc,he,one_mul,mul_assoc,he,mul_one]

def toggleEquiv (m : I → Bool) : Perm (SignedPerm I) :=
  ⟨toggle m,toggle m,toggle_twice m,toggle_twice m⟩

variable [Fintype I]

theorem phase_toggle (m : I → Bool) (g : SignedPerm I) :
    phase m (toggle m g) = if Fixes m g.π then phase m g else -phase m g := by
  rw [toggle,witness_inv,phase_mul,witness_perm,phase_mul]
  change phase (m ∘ g.π.symm) (witness m g.π) * phase m g * phase m (witness m g.π) = _
  rw [← fixes_symm m g.π]
  unfold witness
  split
  next h =>
    rw [ite_eq_right (show ¬ Fixes m g.π.symm from fun e ↦ h.choose_spec (e _)),
      phase_flip,phase_flip,Function.comp_apply]
    have he := h.choose_spec
    cases h₁ : m (g.π.symm h.choose) <;> cases h₂ : m h.choose <;>
      simp [h₁,h₂] at he ⊢
  next h =>
    push Not at h
    rw [ite_eq_left (show Fixes m g.π.symm from h)]
    simp [phase]

theorem stabilize {f : SignedPerm I → ℂ} (hf : Central f) (m : I → Bool) :
    mean (fun g ↦ f g * phase m g) =
      mean (fun g ↦ if Fixes m g.π then f g * phase m g else 0) := by
  let := Fintype.ofFinite (SignedPerm I)
  rw [mean_eq,mean_eq]
  congr 1
  let u := fun g ↦ f g * phase m g
  have he : (∑ g, u g) = ∑ g, u (toggle m g) :=
    (Equiv.sum_comp (toggleEquiv m) u).symm
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [two_mul,two_mul]
  change (∑ g, u g) + (∑ g, u g) = _
  conv_lhs => rhs; rw [he]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  have hf' : f (toggle m g) = f g := hf _ _
  simp only [u,hf',phase_toggle]
  split <;> simp

theorem orbit_mean {f : SignedPerm I → ℂ} (hf : Central f) (m : I → Bool) (p : Perm I) :
    mean (fun g ↦ f g * phase (m ∘ p.symm) g) = mean (fun g ↦ f g * phase m g) := by
  symm
  refine mean_equiv (MulAut.conj (permute p)).toEquiv ?_
  intro g
  change f g * phase m g = f (permute p * g * (permute p)⁻¹) *
    phase (m ∘ p.symm) (permute p * g * (permute p)⁻¹)
  rw [hf,← map_inv,phase_mul,phase_mul,phase_permute,phase_permute]
  simp [Function.comp_def]

end BMSZ.Counting.Wreath
