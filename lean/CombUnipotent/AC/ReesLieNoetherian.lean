import CombUnipotent.AC.ReesOrderEvaluation
import CombUnipotent.AC.ReesOrderCommutators
import CombUnipotent.AC.ReesOrderNoetherian

/-! # Finite two-parameter families are Noetherian in the full operator category
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Polynomial
open scoped Classical

variable {k R L : Type} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup L] [Module k L]
variable (a b : R) (D : L →ₗ[k] R)
    (ha : ∀ r, Commute a r) (hb : ∀ r, Commute b r)
    (h : ∀ x y, ∃ z, D x * D y - D y * D x = a * D z)

variable [Module.Finite k L]

include ha hb h in
/-- The two parameters have order zero. The ambient operator ring
may include all the symmetries and need not itself be Noetherian. -/
theorem lie_part_noetherian : IsNoetherianRing (lieAlgebraPart a b D) := by
  obtain ⟨F,hF⟩ := Module.Finite.fg_top (R := k) (M := L)
  let S := orderGenerators a b D (F : Set L)
  have : IsNoetherianRing (Algebra.adjoin k S) :=
    order_noetherian S (order_finite a b D _ F.finite_toSet)
      (Or.inl (by simp)) (order_homogeneous a b D _)
      (order_commutators a b D ha hb h _ hF)
  let f := (orderEvaluation k R).comp (Algebra.adjoin k S).val
  have H : IsNoetherianRing f.range := isNoetherianRing_of_surjective _ _
    f.rangeRestrict.toRingHom (AlgHom.rangeRestrict_surjective f)
  rw [show f.range = _ from order_image a b D _ hF] at H
  exact H

include ha hb h in
theorem finite_family_noetherian (M : Type) [AddCommGroup M] [Module R M]
    [Module.Finite (lieAlgebraPart a b D) M] : IsNoetherian R M := by
  have := lie_part_noetherian a b D ha hb h
  exact isNoetherian_of_tower (lieAlgebraPart a b D) inferInstance

end BMSZ.AC.Rees
