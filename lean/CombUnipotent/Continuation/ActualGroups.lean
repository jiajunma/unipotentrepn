import CombUnipotent.Continuation.Coordinates

/-! # The coordinate square for the actual reflection subgroup and weight stabilizer -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal

open Roots

def joinBlocks {I J : Type} (U : Subgroup (SignedPerm I)) (V : Subgroup (SignedPerm J))
    {T : Subgroup (SignedPerm (I ⊕ J))} (ht : T = (U.prod V).map blocks) :
    (U × V) ≃* T :=
  (U.prodEquiv V).symm.trans (((U.prod V).equivMapOfInjective blocks blocks_injective).trans
    (MulEquiv.subgroupCongr ht.symm))

theorem joinBlocks_val {I J : Type} (U : Subgroup (SignedPerm I)) (V : Subgroup (SignedPerm J))
    {T : Subgroup (SignedPerm (I ⊕ J))} (ht : T = (U.prod V).map blocks) (z : U × V) :
    (joinBlocks U V ht z).val = blocks (z.1.val,z.2.val) := rfl

variable (xs : DualPart) (s : Kind)

abbrev integral := integralW (ambient (.classical s)) (infinitesimal xs s)
abbrev wall := weightStab (ambient (.classical s)) (infinitesimal xs s)

theorem integral_eq : integral xs s =
    ((factorGroup (Bpart xs s)).prod (factorGroup (Gpart xs s))).map blocks := by
  rw [integral,integral_group]
  cases s <;> rfl

theorem wall_eq : wall xs s =
    ((Bpart xs s).subgroup.prod (Gpart xs s).subgroup).map blocks := by
  rw [wall,actual_stab,Component.bad_subgroup,Component.good_subgroup]

theorem wall_le : wall xs s ≤ integral xs s :=
  weight_integral _ (B_coset xs s) (G_coset xs s) (by omega)

def wallIn : wall xs s →* integral xs s := Subgroup.inclusion (wall_le xs s)

def integralEquiv :=
  joinBlocks (factorGroup (Bpart xs s)) (factorGroup (Gpart xs s)) (integral_eq xs s)

def wallEquiv :=
  joinBlocks (Bpart xs s).subgroup (Gpart xs s).subgroup (wall_eq xs s)

/-- The actual inclusion W_lambda into W_Lambda. The two vertical maps
are the block isomorphisms of (6.20) to (6.22). -/
def actual : Coordinates (wallIn xs s) xs s where
  ambient := (integralEquiv xs s).symm
  stabilizer := (wallEquiv xs s).symm
  square k := by
    obtain ⟨z,rfl⟩ := (wallEquiv xs s).surjective k
    rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_eq]
    apply Subtype.ext
    rfl

end BMSZ.Counting.Continuation
