import CombUnipotent.Cartans.RealParameterNatural
import CombUnipotent.Cartans.RealParameterCoset
import CombUnipotent.Cartans.RealParameterDCoset

/-! # The affine signed action on the two possible half-integral cosets -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB CartanB.Langlands
variable {B G : Type} (m : Bool)

/-- For B and M the good coordinates are half-integral.
For C, D and the two quaternionic types the bad coordinates are half-integral. -/
def weight (ν : B ⊕ G → ℤ) : B ⊕ G → ℤ :=
  if m then doubledAt (Equiv.refl _) ν else CartanD.Langlands.doubledAt (Equiv.refl _) ν

theorem weight_apply (ν : B ⊕ G → ℤ) (i : B ⊕ G) :
    weight m ν i = 2 * ν i + if i.isRight = m then 1 else 0 := by
  cases m <;> cases i <;> rfl

theorem weight_inj : Function.Injective (weight (B := B) (G := G) m) := by
  intro x y h
  funext i
  have he := congrFun h i
  rw [weight_apply, weight_apply] at he
  omega

def linear (g : IntegralWeyl B G) := lattice (Equiv.refl _) (block (Equiv.refl _) g)

theorem linear_one (x : B ⊕ G → ℤ) : linear 1 x = x := by
  funext i
  norm_num [linear, lattice, unitSign]
  rfl

theorem linear_mul (g h : IntegralWeyl B G) (x : B ⊕ G → ℤ) :
    linear (g*h) x = linear g (linear h x) := by
  unfold linear
  rw [map_mul, lattice_product]

theorem affine_exists (g : IntegralWeyl B G) (ν : B ⊕ G → ℤ) :
    ∃ μ, weight m μ = linear g (weight m ν) := by
  cases m
  · have he := (CartanD.Langlands.full_integral (Equiv.refl _) (block (Equiv.refl _) g)).mpr
      ⟨g,rfl,fun _ h ↦ block_inj _ h⟩
    exact ((CartanD.Langlands.parameterize _ _).mp
      ((he _).mpr (CartanD.Langlands.in_coset _ ν))).exists
  · have he := (full_integral (Equiv.refl _) (block (Equiv.refl _) g)).mpr
      ⟨g,rfl,fun _ h ↦ block_inj _ h⟩
    exact ((parameterize _ _).mp ((he _).mpr (in_coset _ ν))).exists

def act (g : IntegralWeyl B G) (ν : B ⊕ G → ℤ) := (affine_exists m g ν).choose

theorem weight_act (g : IntegralWeyl B G) (ν : B ⊕ G → ℤ) :
    weight m (act m g ν) = linear g (weight m ν) := (affine_exists m g ν).choose_spec

theorem weight_add (ν β : B ⊕ G → ℤ) : weight m (ν+β) = weight m ν + 2 • β := by
  ext i
  rw [weight_apply, Pi.add_apply, Pi.add_apply, weight_apply, Pi.smul_apply, two_smul]
  omega

def action (B G : Type) : Coset (IntegralWeyl B G) (B ⊕ G → ℤ) where
  act := act m
  linear := linear
  one x := weight_inj m (by rw [weight_act, linear_one])
  mul g h x := weight_inj m (by rw [weight_act, linear_mul, weight_act, weight_act])
  translate g x y := weight_inj m (by rw [weight_act, weight_add, weight_add, weight_act,
    map_add, map_nsmul])

end BMSZ.Counting.RealTorus.Coherent.Signed
