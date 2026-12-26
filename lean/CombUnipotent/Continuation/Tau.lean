import CombUnipotent.Continuation.Pairing

/-! # Parabolic operators and duality of tau-invariants in Counting §§3–4 -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable [Finite G] {J : Type} (r : J → G) (χ : G →* ℂ)
  (ρ : Representation ℂ G V)

def parabolic (S : Set J) : Subgroup G := Subgroup.closure (r '' S)

def parSum (K : Subgroup G) : Module.End ℂ V :=
  let := Fintype.ofFinite K
  ∑ g : K, ρ g.val

theorem par_apply (K : Subgroup G) [k : Fintype K] (v : V) :
    parSum ρ K v = ∑ g : K, ρ g.val v := by
  rw [Subsingleton.elim k (Fintype.ofFinite K)]
  simp only [parSum, LinearMap.sum_apply]

theorem sym_par [Fintype G] (K : Subgroup G) : Symmetric ρ (parSum ρ K) := by
  let := Fintype.ofFinite K
  intro f x y
  rw [par_apply,par_apply,pair_sum,sum_pair]
  exact Fintype.sum_equiv (Equiv.inv K) _ _ fun k ↦ pair_subst ρ f x y k.val

theorem sym_sign [Fintype G] (hq : ∀ g, χ g * χ g = 1) (K : Subgroup G) :
    Symmetric ρ (parSum (twist χ ρ) K) := by
  let := Fintype.ofFinite K
  intro f x y
  rw [par_apply,par_apply,pair_sum,sum_pair]
  exact Fintype.sum_equiv (Equiv.inv K) _ _ fun k ↦ signed_subst ρ χ hq f x y k.val

/-- The numerator of the operator e_S. -/
def num (S : Set J) : Module.End ℂ V :=
  parSum ρ (parabolic r Sᶜ) * parSum (twist χ ρ) (parabolic r S)

def normalized (S : Set J) : Module.End ℂ V :=
  ((Nat.card (parabolic r Sᶜ) : ℂ) * Nat.card (parabolic r S))⁻¹ • num r χ ρ S

def tau : Set (Set J) := {S | normalized r χ ρ S ≠ 0}

theorem mem_tau (S : Set J) : S ∈ tau r χ ρ ↔ num r χ ρ S ≠ 0 := by
  let := Fintype.ofFinite (parabolic r Sᶜ)
  let := Fintype.ofFinite (parabolic r S)
  have h := mul_ne_zero (complex_card_ne_zero (parabolic r Sᶜ))
    (complex_card_ne_zero (parabolic r S))
  exact not_congr (IsUnit.smul_eq_zero (isUnit_iff_ne_zero.mpr (inv_ne_zero h)))

omit [Finite G] in
theorem twist_twice (hq : ∀ g, χ g * χ g = 1) : twist χ (twist χ ρ) = ρ := by
  apply MonoidHom.ext
  intro g
  change χ g • χ g • ρ g = ρ g
  rw [smul_smul,hq,one_smul]

theorem tau_twist (hq : ∀ g, χ g * χ g = 1) (S : Set J) :
    S ∈ tau r χ (twist χ ρ) ↔ Sᶜ ∈ tau r χ ρ := by
  let := Fintype.ofFinite G
  rw [mem_tau,mem_tau,num,num,compl_compl,twist_twice χ ρ hq]
  exact reverse_ne ρ (sym_sign χ ρ hq _) (sym_par ρ _)

end BMSZ.Counting.Continuation
