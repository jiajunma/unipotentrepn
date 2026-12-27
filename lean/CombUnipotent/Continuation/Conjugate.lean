import CombUnipotent.Continuation.Absolute

/-! # The stabilizer isomorphism, including all repeated coordinates -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal

open Roots
variable {I J : Type} {x : I → ℤ} {y : J → ℤ}

theorem renamed_mem (d : I ≃ J) (g : SignedPerm I) :
    rename d g ∈ stabilizer (x ∘ d.symm) ↔ g ∈ stabilizer x := by
  constructor
  · intro h i
    simpa only [Function.comp_apply,rename_perm,rename_sign,Equiv.symm_apply_apply] using h (d i)
  · intro h j
    obtain ⟨i,rfl⟩ := d.surjective j
    simpa only [Function.comp_apply,rename_perm,rename_sign,Equiv.symm_apply_apply] using h i

theorem conjugate_mem_iff {g : SignedPerm J} {z : J → ℤ} {k : SignedPerm J}
    (hs : Sends k z y) :
    k * g * k⁻¹ ∈ stabilizer y ↔ g ∈ stabilizer z := by
  constructor
  · intro hg
    have he : Sends (k * g * k⁻¹) y y := hg
    have hh := (hs.inv.mul he).mul hs
    change Sends g z z
    simpa only [← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] using hh
  · intro hg
    exact (hs.mul (show Sends g z z from hg)).mul hs.inv

variable {c : Component} (d : c.I ≃ J) {k : SignedPerm J}

def signedRelabel (k : SignedPerm J) := (signedCongr d).trans (MulAut.conj k)

theorem signedRelabel_val (k : SignedPerm J) (g : SignedPerm c.I) :
    signedRelabel d k g = k * rename d g * k⁻¹ := rfl

theorem stabilizer_map (hx : ∀ i, c.x i ≠ 0) (hs : Sends k (c.x ∘ d.symm) y) :
    c.subgroup.map (signedRelabel d k).toMonoidHom = stabilizer y := by
  have he : c.subgroup = stabilizer c.x := by
    rw [Component.subgroup,inf_eq_right.mpr (stabilizer_even hx),ite_self]
  rw [he]
  ext g
  obtain ⟨g,rfl⟩ := (signedRelabel d k).surjective g
  constructor
  · rintro ⟨a,ha,ha'⟩
    have : a = g := (signedRelabel d k).injective ha'
    subst a
    exact (conjugate_mem_iff hs).mpr ((renamed_mem d g).mpr ha)
  · intro hg
    exact ⟨g,(renamed_mem d g).mp ((conjugate_mem_iff hs).mp hg),rfl⟩

def toStabilizer (hx : ∀ i, c.x i ≠ 0) (hs : Sends k (c.x ∘ d.symm) y) :
    c.subgroup ≃* stabilizer y :=
  ((signedRelabel d k).subgroupMap c.subgroup).trans
    (MulEquiv.subgroupCongr (stabilizer_map d hx hs))

theorem toStabilizer_val (hx : ∀ i, c.x i ≠ 0) (hs : Sends k (c.x ∘ d.symm) y)
    (g : c.subgroup) : (toStabilizer d hx hs g).val = k * rename d g.val * k⁻¹ := rfl

end BMSZ.Counting.Continuation
