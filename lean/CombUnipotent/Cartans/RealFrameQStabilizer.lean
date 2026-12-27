import CombUnipotent.Cartans.RealFrameQRealizations

/-! # The stabilizer and returning Weyl element extracted from the marked subgroup -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealMatrix Standard Regular
open CartanB.Langlands.Chamber (Plane)
variable {t s r n : ℕ} {T K L B G : Type} [Group L]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {M : Model T K L t s r} {e : B ⊕ G ≃ Axis T K} {o : I t s r ≃ Fin n}

variable {W : Type} [Group W]

theorem Model.real_injective (M : Model T K L t s r) : Function.Injective (realMap T M.φ) := by
  intro x y h
  apply (move M.a).injective
  apply M.W.injective
  rw [M.incl,M.incl]
  apply congrArg (Q.embed t M.b)
  apply (signedCongr (Q.pad t M.b)).injective
  exact (move_real M.a M.b M.φ x).symm.trans
    ((congrArg (rename (pad M.a M.b)) h).trans (move_real M.a M.b M.φ y))

theorem Model.compact_injective (M : Model T K L t s r) : Function.Injective M.φ := by
  intro x y h
  have he : realMap T M.φ (1,x) = realMap T M.φ (1,y) := by
    change Roots.blocks ((reorder _ 1).val,M.φ x) = _
    rw [h]
    rfl
  exact congrArg Prod.snd (M.real_injective he)

namespace Marked
variable (x : Marked C M e o) (h : x.read = 1) (ρ : W →* CartanSp.Cross B G)

def stab (h : x.read = 1) : Subgroup W where
  carrier := {w | x.Related x (ρ w)}
  one_mem' := by rw [Set.mem_ofPred_eq,x.criterion _ h,map_one,map_one]; exact one_mem _
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq,x.criterion _ h,map_mul] at *
    exact mul_mem ha hb
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq,x.criterion _ h,map_inv] at *
    exact inv_mem ha

theorem stab_eq :
    x.stab ρ h = (realMap _ M.φ).range.comap ((block e).comp ρ) :=
  Subgroup.ext fun _ ↦ x.criterion _ h

variable (w : x.stab ρ h)

theorem exists_return : ∃ g, realMap _ M.φ g = block e (ρ w.val) :=
  (x.criterion _ h).mp w.property

def returning : x.stab ρ h →* H T × L where
  toFun z := (x.exists_return h ρ z).choose
  map_one' := M.real_injective (by
    rw [(x.exists_return h ρ 1).choose_spec,Subgroup.coe_one,map_one,map_one,map_one])
  map_mul' a b := M.real_injective (by
    rw [(x.exists_return h ρ (a*b)).choose_spec,map_mul,
      (x.exists_return h ρ a).choose_spec,(x.exists_return h ρ b).choose_spec,
      Subgroup.coe_mul,map_mul,map_mul])

theorem returning_eq : block e (ρ w.val) = realMap _ M.φ (x.returning h ρ w) :=
  (x.exists_return h ρ w).choose_spec.symm

end Marked

end BMSZ.Counting.CartanQ.Langlands
