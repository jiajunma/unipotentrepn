import CombUnipotent.CrossAction.StandardMap

/-! # Proposition 6.14 from KLV matrices on generators and transition coefficients -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

variable {G H V W A C : Type} [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {b : Basis A ℂ V} {t : Basis C ℂ W} {m : A → C}
variable {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {b' : Basis A ℂ V}
  {t' : Basis C ℂ W} [Finite A] [Finite C]

/-- Data read from the KLV algorithm. The matrices on the standard
basis are needed only at generators of the chosen subgroup. -/
structure KLV (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (b b' : Basis A ℂ V) (t t' : Basis C ℂ W) (m : A → C) where
  gens : Set G
  generates : Subgroup.closure gens = ⊤
  standard (g : G) : g ∈ gens →
    ∀ i, Column b t m (ρ g (b i)) (σ g (t (m i)))
  transition (i : A) : Column b t m (b' i) (t' (m i))

namespace KLV
variable (d : KLV ρ σ b b' t t' m)

include d in
theorem intertwines (hi : Function.Injective m) (g : G) (x : V) :
    extend b t m (ρ g x) = σ g (extend b t m x) := by
  have hg : g ∈ Subgroup.closure d.gens := by rw [d.generates]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction generalizing x with
  | mem g hg =>
    have h : (extend b t m).comp (ρ g) = (σ g).comp (extend b t m) := by
      apply b.ext
      intro i
      simp only [LinearMap.comp_apply,extend_apply]
      exact (d.standard g hg i).map hi
    exact LinearMap.congr_fun h x
  | one => simp
  | mul g k _ _ hg hk =>
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,hg,hk]
  | inv g _ hg =>
    have he := congrArg (σ g⁻¹) (hg (ρ g⁻¹ x))
    simpa only [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,mul_inv_cancel,map_one,
      one_apply_eq_self] using he.symm

def map (hi : Function.Injective m) : ρ.IntertwiningMap σ where
  toLinearMap := extend b t m
  isIntertwining' g := LinearMap.ext (d.intertwines hi g)

theorem prop_6_14 (hi : Function.Injective m) :
    Function.Injective (d.map hi) ∧ (∀ i, d.map hi (b i) = t (m i)) ∧
      ∀ i, d.map hi (b' i) = t' (m i) :=
  ⟨extend_injective b t hi, fun i ↦ extend_apply i, fun i ↦ (d.transition i).map hi⟩

include d in
theorem product (hi : Function.Bijective m) : Nonempty (ρ.Equiv σ) :=
  ⟨(d.map hi.1).ofBijective (extend_bijective b t hi)⟩

end KLV

end BMSZ.Counting.CrossAction
