import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # The signed permutation group and its parity character (7.3) -/

noncomputable section

namespace BMSZ.Counting
open Equiv

/-- The action on a coordinate vector is eᵢ ↦ εᵢ e_{π(i)}. -/
@[ext] structure SignedPerm (I : Type*) where
  π : Perm I
  ε : I → ℂ
  sq : ∀ i, ε i * ε i = 1

namespace SignedPerm
variable {I : Type*}

instance : Group (SignedPerm I) where
  one := ⟨1,fun _ ↦ 1,by simp⟩
  mul g h := ⟨g.π*h.π,fun i ↦ g.ε (h.π i) * h.ε i,fun i ↦ by
    rw [mul_mul_mul_comm,g.sq,h.sq,mul_one]⟩
  inv g := ⟨g.π⁻¹,fun i ↦ g.ε (g.π⁻¹ i),fun _ ↦ g.sq _⟩
  mul_assoc g h k := by
    apply SignedPerm.ext (mul_assoc _ _ _)
    exact funext fun i ↦ mul_assoc _ _ _
  one_mul g := by
    refine SignedPerm.ext ?_ ?_
    · exact one_mul g.π
    exact funext fun i ↦ one_mul _
  mul_one g := by
    refine SignedPerm.ext ?_ ?_
    · exact mul_one g.π
    exact funext fun i ↦ mul_one _
  inv_mul_cancel g := by
    apply SignedPerm.ext (inv_mul_cancel _)
    ext i
    change g.ε (g.π⁻¹ (g.π i)) * g.ε i = 1
    simp [g.sq]

@[simp] theorem one_perm : (1 : SignedPerm I).π = 1 := rfl
@[simp] theorem mul_perm (g h : SignedPerm I) : (g*h).π = g.π*h.π := rfl
@[simp] theorem inv_perm (g : SignedPerm I) : (g⁻¹).π = g.π⁻¹ := rfl
@[simp] theorem one_sign (i : I) : (1 : SignedPerm I).ε i = 1 := rfl
@[simp] theorem mul_sign (g h : SignedPerm I) (i : I) : (g*h).ε i = g.ε (h.π i) * h.ε i := rfl
@[simp] theorem inv_sign (g : SignedPerm I) (i : I) : (g⁻¹).ε i = g.ε (g.π⁻¹ i) := rfl

theorem signs (g : SignedPerm I) (i : I) : g.ε i = 1 ∨ g.ε i = -1 :=
  mul_self_eq_one_iff.mp (g.sq i)

instance [Finite I] : Finite (SignedPerm I) := by
  classical
  let := Fintype.ofFinite I
  refine Finite.of_injective (fun g : SignedPerm I ↦ (g.π,fun i ↦ decide (g.ε i = 1))) ?_
  intro g h he
  obtain ⟨hπ,hε⟩ := Prod.mk.inj he
  apply SignedPerm.ext hπ
  funext i
  have ha := congrFun hε i
  rcases g.signs i with h₁|h₁ <;> rcases h.signs i with h₂|h₂ <;>
    simp [h₁,h₂] at ha ⊢ <;> first | exact ha | exact ha.symm

def permute : Perm I →* SignedPerm I where
  toFun p := ⟨p,fun _ ↦ 1,by simp⟩
  map_one' := rfl
  map_mul' _ _ := SignedPerm.ext rfl (funext fun _ ↦ (one_mul _).symm)

@[simp] theorem permute_perm (p : Perm I) : (permute p).π = p := rfl
@[simp] theorem permute_sign (p : Perm I) (i : I) : (permute p).ε i = 1 := rfl

def flip [DecidableEq I] (i : I) : SignedPerm I :=
  ⟨1,fun j ↦ if j = i then -1 else 1,by intro j; split <;> simp⟩

variable [Fintype I]

def parity : SignedPerm I →* ℂ where
  toFun g := ∏ i, g.ε i
  map_one' := by simp
  map_mul' g h := by
    simp only [mul_sign,Finset.prod_mul_distrib]
    rw [Equiv.prod_comp h.π g.ε]

theorem parity_apply (g : SignedPerm I) : parity g = ∏ i, g.ε i := rfl

@[simp] theorem parity_sq (g : SignedPerm I) : parity g * parity g = 1 := by
  rw [parity_apply,← Finset.prod_mul_distrib]
  simp [g.sq]

@[simp] theorem parity_flip [DecidableEq I] (i : I) : parity (flip i) = -1 := by
  simp [parity_apply,flip]

@[simp] theorem parity_permute (p : Perm I) : parity (permute p) = 1 := by
  simp [parity_apply]

/-- The subgroup W′ in (7.3). -/
def even (I : Type*) [Fintype I] : Subgroup (SignedPerm I) where
  carrier := {g | parity g = 1}
  one_mem' := map_one _
  mul_mem' {a b} ha hb := by change parity _ = _; rw [map_mul,show parity a = 1 from ha,
    show parity b = 1 from hb,mul_one]
  inv_mem' {a} ha := by
    have h := map_mul parity a⁻¹ a
    rw [inv_mul_cancel,map_one,show parity a = 1 from ha,mul_one] at h
    exact h.symm

theorem mem_even {g : SignedPerm I} : g ∈ even I ↔ parity g = 1 := Iff.rfl

end SignedPerm
end BMSZ.Counting
