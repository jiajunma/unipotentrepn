import CombUnipotent.Cartans.OrbitMatch
import CombUnipotent.Continuation.Labeling
import CombUnipotent.CrossAction.Induction

/-! # Coordinate changes on Cartan inducing characters -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {I J : Type}

/-- Changing the matching of letters acts by a pure permutation. -/
theorem change_rename (d e : I ≃ J) (g : SignedPerm I) :
    rename e g = permute (d.symm.trans e) * rename d g * (permute (d.symm.trans e))⁻¹ := by
  apply eq_mul_inv_of_mul_eq
  refine SignedPerm.ext (Equiv.ext ?_) (funext ?_)
  · intro j
    obtain ⟨i,rfl⟩ := d.surjective j
    simp
  · intro j
    obtain ⟨i,rfl⟩ := d.surjective j
    simp

variable [Fintype I] [Fintype J]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Fintype I] [Fintype J] [FiniteDimensional ℂ V] in
theorem char_rename (ρ : Representation ℂ (SignedPerm J) V)
    (d e : I ≃ J) (g : SignedPerm I) :
    ρ.character (rename d g) = ρ.character (rename e g) := by
  rw [change_rename d e,char_conj]

omit [FiniteDimensional ℂ V] in
theorem down_rename (ρ : Representation ℂ (even J) V)
    (d e : I ≃ J) (g : even I) :
    ρ.character (evenCongr d g) = ρ.character (evenCongr e g) := by
  let k : even J := ⟨permute (d.symm.trans e),mem_even.mpr (parity_permute _)⟩
  have h : evenCongr e g = k * evenCongr d g * k⁻¹ := Subtype.ext (change_rename _ _ _)
  rw [h,char_conj]

theorem even_normal (I : Type) [Fintype I] : (even I).Normal := by
  constructor
  intro g hg k
  rw [mem_even,map_mul,map_mul,mem_even.mp hg,mul_one,parity_inv,parity_sq]

def twistEven (k : SignedPerm I) : even I ≃* even I :=
  let := even_normal I
  MulAut.conjNormal k

theorem twistEven_val (k : SignedPerm I) (g : even I) :
    (twistEven k g).val = k * g.val * k⁻¹ := rfl

theorem ind_rename {K : Type} [Group K] [Finite K] (φ : K →* SignedPerm I)
    (ρ : Representation ℂ K V) (d : I ≃ J) (g : SignedPerm J) :
    (ind ((rename d).comp φ) ρ).character g =
      (ind φ ρ).character (rename d.symm g) := by
  let e := signedCongr d
  have h := (CrossAction.trans e.toMonoidHom φ ρ).symm.trans
    (CrossAction.along_iso e (ind φ ρ))
  exact congrFun h g

end BMSZ.Counting.Cartans
