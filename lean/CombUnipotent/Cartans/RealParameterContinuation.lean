import CombUnipotent.Cartans.RealParameterRegular

/-! # The coherent continuation representation of Counting, equation (3.1) -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

variable {L V W : Type} [AddCommGroup L] [AddCommGroup V] [Module ℂ V] [Group W]

/-- In coordinates centred at a chosen weight the Weyl action is affine.
The linear part acts on tensor weights. -/
structure Coset (W L : Type) [Group W] [AddCommGroup L] where
  act : W → L → L
  linear : W → L →+ L
  one (x : L) : act 1 x = x
  mul (g h : W) (x : L) : act (g*h) x = act g (act h x)
  translate (g : W) (x y : L) : act g (x+y) = act g x + linear g y

namespace Coset
variable (A : Coset W L)

def perm (g : W) : Equiv.Perm L where
  toFun := A.act g
  invFun := A.act g⁻¹
  left_inv x := by rw [← A.mul, inv_mul_cancel, A.one]
  right_inv x := by rw [← A.mul, mul_inv_cancel, A.one]

theorem one_linear (x : L) : A.linear 1 x = x := by
  have h := A.translate 1 0 x
  rwa [zero_add, A.one, A.one, zero_add, eq_comm] at h

theorem mul_linear (g h : W) (x : L) : A.linear (g*h) x = A.linear g (A.linear h x) := by
  have he := A.translate (g*h) 0 x
  rw [A.mul, A.translate, A.translate, A.mul] at he
  exact (add_left_cancel he).symm

def comp {H : Type} [Group H] (φ : H →* W) : Coset H L where
  act g := A.act (φ g)
  linear g := A.linear (φ g)
  one x := by rw [map_one, A.one]
  mul g h x := by rw [map_mul, A.mul]
  translate g := A.translate (φ g)

end Coset

namespace System

variable (P : System L V) (A : Coset W L)

structure Invariant : Prop where
  block (g : W) (ν : L) : P.block (A.act g ν) = P.block ν
  weights (g : W) (f : P.F) : (P.weights f).map (A.linear g) = P.weights f

variable {P A} (D : P.Invariant A)

include D in
theorem Invariant.stable (g : W) (F : P.space) :
    (fun ν ↦ F.val (A.act g ν)) ∈ P.space := by
  constructor
  · intro ν
    rw [← D.block g ν]
    exact F.property.1 _
  · intro f ν
    have he := F.property.2 f (A.act g ν)
    conv_rhs at he => rw [← D.weights g f, Multiset.map_map]
    simp only [A.translate]
    exact he

/-- The inverse in equation (3.1) gives a left action. -/
def continuation : Representation ℂ W P.space where
  toFun g :=
    { toFun F := ⟨_, D.stable g⁻¹ F⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro F
    exact Subtype.ext (funext fun ν ↦ congrArg F.val (by rw [inv_one, A.one]))
  map_mul' g h := by
    apply LinearMap.ext
    intro F
    exact Subtype.ext (funext fun ν ↦ congrArg F.val (by rw [mul_inv_rev, A.mul]))

theorem continuation_apply (g : W) (F : P.space) (ν : L) :
    (continuation D g F).val ν = F.val (A.act g⁻¹ ν) := rfl

end System

end BMSZ.Counting.RealTorus.Coherent
