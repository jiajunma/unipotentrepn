import CombUnipotent.AC.CentralPowers
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.RingHom

/-! # The graded layers and descent to the commutative zeroth layer -/

noncomputable section

namespace BMSZ.AC.Saturation
open Module

variable {B : Type} [Ring B] {H : Ideal B} [H.IsTwoSided]
  {z : Parameter B} {C : Type} [CommRing C]


namespace Parameter
variable (z : Parameter B) (H : Ideal B) [H.IsTwoSided]

def next (n : ℕ) : Submodule B (z.level H n) :=
  Submodule.comap (z.level H n).subtype (z.level H (n+1))

abbrev Layer (n : ℕ) := (z.level H n) ⧸ z.next H n

def project (n : ℕ) : z.level H n →ₗ[B] z.Layer H n := (z.next H n).mkQ

theorem project_surjective (n : ℕ) : Function.Surjective (z.project H n) :=
  (z.next H n).mkQ_surjective

theorem project_zero (n : ℕ) (x : z.level H n) :
    z.project H n x = 0 ↔ x.val ∈ z.level H (n+1) :=
  Submodule.Quotient.mk_eq_zero (z.next H n)

/-- Multiplication by the parameter between adjacent levels. -/
def raise (n : ℕ) : z.level H n →ₗ[B] z.level H (n+1) where
  toFun x := ⟨z.t*x.val,(z.shifted H n _).mpr x.property⟩
  map_add' x y := Subtype.ext (mul_add _ x.val y.val)
  map_smul' b x := Subtype.ext (show z.t*(b*x.val) = b*(z.t*x.val) from
    (z.central b).left_comm _)

def shift (n : ℕ) : z.Layer H n →ₗ[B] z.Layer H (n+1) :=
  (z.next H n).mapQ (z.next H (n+1)) (z.raise H n)
    fun x hx ↦ (z.shifted H (n+1) x.val).mpr hx

theorem shift_apply (n : ℕ) (x : z.level H n) :
    z.shift H n (z.project H n x) = z.project H (n+1) (z.raise H n x) :=
  rfl

theorem shift_injective (n : ℕ) : Function.Injective (z.shift H n) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨x,rfl⟩ := z.project_surjective H n y
  apply (z.project_zero H n x).mpr
  apply (z.shifted H (n+1) x.val).mp
  exact (z.project_zero H (n+1) (z.raise H n x)).mp hy

theorem kills [IsNoetherianRing B] {a : B} (ha : a ∈ z.level H 1)
    (n : ℕ) (x : z.Layer H n) : a • x = 0 := by
  obtain ⟨b,rfl⟩ := z.project_surjective H n x
  rw [← map_smul,z.project_zero H]
  exact Nat.add_comm 1 n ▸ z.product H ha b.property

end Parameter

/-- A presentation of the zeroth layer, not a splitting of the reduction. -/
structure Base (z : Parameter B) (H : Ideal B) [H.IsTwoSided] (C : Type) [CommRing C] where
  reduce : B →+* C
  onto : Function.Surjective reduce
  kernel : ∀ x, x ∈ z.level H 1 ↔ reduce x = 0

namespace Base
variable (p : Base z H C)

@[instance_reducible]
def acts (p : Base z H C) (n : ℕ) : SMul C (z.Layer H n) :=
  ⟨fun c x ↦ (p.onto c).choose • x⟩

theorem acts_apply [IsNoetherianRing B] (n : ℕ) (a : B) (x : z.Layer H n) :
    letI := p.acts n
    p.reduce a • x = a • x := by
  change (p.onto (p.reduce a)).choose • x = a • x
  rw [← sub_eq_zero,← sub_smul]
  apply z.kills H
  rw [p.kernel,map_sub,(p.onto _).choose_spec,sub_self]

/-- The action is independent of the representatives because G₁Gₙ ⊆ Gₙ₊₁. -/
@[instance_reducible]
def scalars [IsNoetherianRing B] (p : Base z H C) (n : ℕ) : Module C (z.Layer H n) :=
  letI := p.acts n
  p.onto.moduleLeft p.reduce (p.acts_apply n)

end Base

end BMSZ.AC.Saturation
