import CombUnipotent.AC.ReesCommutingImage
import CombUnipotent.AC.ReesOrderPieces
import CombUnipotent.AC.NoetherianFibre
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # A left Noetherian criterion using an auxiliary order variable
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Polynomial
open scoped Classical

variable {k R : Type} [Field k] [Ring R] [Algebra k R]

open Saturation

theorem order_noetherian (S : Set R[X]) (hf : S.Finite)
    (hx : (X : R[X]) ∈ S)
    (hs : ∀ z ∈ S, ∃ n a, z = monomial n a)
    (hc : ∀ x ∈ S, ∀ y ∈ S, ∃ w ∈ Algebra.adjoin k S, x * y - y * x = X * w) :
    IsNoetherianRing (Algebra.adjoin k S) := by
  let B := Algebra.adjoin k S
  let z := orderVariable B (Algebra.subset_adjoin hx)
  let T := B ⧸ z.power 1
  let π : B →ₐ[k] T := Ideal.Quotient.mkₐ k _
  have hp : Function.Surjective π := Ideal.Quotient.mkₐ_surjective _ _
  have comm : ∀ x y : T, x * y = y * x := by
    refine commute_projection π hp (((↑) : B → R[X]) ⁻¹' S)
      Algebra.adjoin_adjoin_coe_preimage ?_
    intro x hx' y hy'
    obtain ⟨w,hw,e⟩ := hc x.val hx' y.val hy'
    change π x * π y = π y * π x
    rw [← sub_eq_zero,← map_mul,← map_mul,← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    refine ⟨⟨w,hw⟩,?_⟩
    rw [pow_one]
    exact Subtype.ext e.symm
  let : CommRing T := { (inferInstance : Ring T) with mul_comm := comm }
  have : Algebra.FiniteType k B := by
    have hu : (((↑) : B → R[X]) ⁻¹' S).Finite :=
      hf.preimage Subtype.val_injective.injOn
    refine ⟨hu.toFinset,?_⟩
    rw [Set.Finite.coe_toFinset]
    exact Algebra.adjoin_adjoin_coe_preimage
  have : Algebra.FiniteType k T := Algebra.FiniteType.of_surjective π hp
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing k T
  let f : SpecialFibre z T :=
    ⟨π.toRingHom,hp,fun _ ↦ Ideal.Quotient.eq_zero_iff_mem.symm⟩
  exact left_noetherian f (orderPieces B (Algebra.subset_adjoin hx) (mono_adjoin S hs))

end BMSZ.AC.Rees
