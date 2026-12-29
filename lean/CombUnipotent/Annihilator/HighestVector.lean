import CombUnipotent.Annihilator.BorelCentral
import CombUnipotent.Annihilator.NegativeSpan
import Mathlib.Algebra.Lie.LieTheorem

/-! # A highest vector in a module locally finite for the Borel -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag
open Module LieModule Wall
open scoped Classical

variable {D : LieData} (B : Flag D)

variable {M : Fibre D.U}

theorem commutator_action (M : Fibre D.U) (X Y : D.L) (v : M.V) :
    M.d (D.gen ⁅X,Y⁆) v = M.d (D.gen X) (M.d (D.gen Y) v) -
      M.d (D.gen Y) (M.d (D.gen X) v) := by
  rw [← LieAlgebra.ad_apply ℂ,D.bracket_gen,map_sub,map_mul,map_mul,LinearMap.sub_apply,
    mul_apply_eq_comp,mul_apply_eq_comp]

/-- Restriction of the enveloping-algebra action to the Borel. -/
@[instance_reducible]
def restrictAction (M : Fibre D.U) : LieRingModule B.b M.V where
  bracket X x := M.d (D.gen X.val) x
  add_lie X Y x := by
    change M.d (D.gen (X.val + Y.val)) x = _
    rw [map_add,map_add,LinearMap.add_apply]
  lie_add X x y := map_add _ _ _
  leibniz_lie X Y x := by
    change M.d (D.gen X.val) (M.d (D.gen Y.val) x) =
      M.d (D.gen ⁅X.val,Y.val⁆) x + M.d (D.gen Y.val) (M.d (D.gen X.val) x)
    rw [commutator_action,sub_add_cancel]

theorem borel_eigen (h : B.LocallyFinite M) (hn : Nontrivial M.V) :
    ∃ (χ : Dual ℂ B.b) (v : M.V), v ≠ 0 ∧
      ∀ X : B.b, M.d (D.gen X.val) v = χ X • v := by
  obtain ⟨x,hx⟩ := exists_ne (0 : M.V)
  obtain ⟨U,hu,hxu,hs⟩ := h x
  let _ := B.restrictAction M
  have : LieModule ℂ B.b M.V := {
    smul_lie := by
      intro a X v
      change M.d (D.gen (a • X.val)) v = a • M.d (D.gen X.val) v
      rw [map_smul,map_smul,LinearMap.smul_apply]
    lie_smul := fun a X v ↦ map_smul (M.d (D.gen X.val)) a v }
  let V : LieSubmodule ℂ B.b M.V :=
    { toSubmodule := U
      lie_mem := fun {X v} hv ↦ hs X v hv }
  have : Nontrivial V := nontrivial_of_ne (⟨x,hxu⟩ : V) 0 (fun e ↦ hx (congrArg Subtype.val e))
  have : FiniteDimensional ℂ V := Module.Finite.of_fg hu
  have := B.solvable
  obtain ⟨χ,hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable ℂ B.b V
  obtain ⟨⟨v,hv⟩,hne⟩ := exists_ne (0 : weightSpace V χ)
  refine ⟨χ,v.val,fun e ↦ hne (Subtype.ext (Subtype.ext e)),fun Y ↦ ?_⟩
  exact congrArg Subtype.val ((mem_weightSpace χ _).mp hv Y)

end BMSZ.Counting.Continuation.AV.Flag
