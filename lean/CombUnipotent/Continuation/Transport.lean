import CombUnipotent.Continuation.Tau

/-! # Weak Vogan duality on the actual parabolic operators -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable [Finite G] {J : Type} (r : J → G) (χ : G →* ℂ)
  {ρ : Representation ℂ G V}
  {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ G W}

theorem map_par (f : V →ₗ[ℂ] W) (hf : ∀ g v, f (ρ g v) = σ g (f v))
    (K : Subgroup G) (x : V) :
    f (parSum ρ K x) = parSum σ K (f x) := by
  let := Fintype.ofFinite K
  simp only [par_apply,map_sum,hf]

theorem map_num (f : ρ.IntertwiningMap σ) (S : Set J) (x : V) :
    f (num r χ ρ S x) = num r χ σ S (f x) := by
  have hf : ∀ g v, f.toLinearMap (ρ g v) = σ g (f.toLinearMap v) :=
    fun g v ↦ IntertwiningMap.isIntertwining ρ σ f g v
  have ht : ∀ g v, f.toLinearMap (twist χ ρ g v) = twist χ σ g (f.toLinearMap v) := by
    intro g v
    change f.toLinearMap (χ g • ρ g v) = χ g • σ g (f.toLinearMap v)
    rw [map_smul,hf]
  change f.toLinearMap (num r χ ρ S x) = num r χ σ S (f.toLinearMap x)
  rw [num,num,mul_apply_eq_comp,mul_apply_eq_comp,map_par _ hf,map_par _ ht]

theorem tau_sub (f : ρ.IntertwiningMap σ) (hi : Function.Injective f) :
    tau r χ ρ ⊆ tau r χ σ := by
  intro S hs
  rw [mem_tau] at hs ⊢
  intro hz
  apply hs
  ext v
  apply hi
  rw [map_num,hz]
  exact (map_zero f).symm

theorem tau_equiv (e : ρ.Equiv σ) : tau r χ ρ = tau r χ σ :=
  Set.Subset.antisymm (tau_sub r χ e.toIntertwiningMap e.toLinearEquiv.injective)
    (tau_sub r χ e.symm.toIntertwiningMap e.symm.toLinearEquiv.injective)

/-- Definition 4.20 translated to multiplicity spaces. -/
theorem lem_4_21 (hq : ∀ g, χ g * χ g = 1) (e : σ.Equiv (twist χ ρ)) :
    tau r χ σ = (·ᶜ) ⁻¹' tau r χ ρ := by
  rw [tau_equiv r χ e]
  exact Set.ext (tau_twist r χ ρ hq)

end BMSZ.Counting.Continuation
