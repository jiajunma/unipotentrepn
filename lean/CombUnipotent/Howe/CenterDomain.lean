import CombUnipotent.AC.ClassicalReductive
import CombUnipotent.Annihilator.WordSpan
import CombUnipotent.Annihilator.LeadingShort
import CombUnipotent.Annihilator.LeadingInjective

/-!
# Cancellation in the enveloping algebra of the defining matrices

The PBW word basis and the leading coefficient comparison show
that right multiplication by a nonzero vector is injective. This
includes the zero Lie algebra and the orthogonal plane.
-/

noncomputable section
namespace BMSZ.Howe.CenterIndex
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Module BMSZ.Counting.Continuation BMSZ.Counting.Continuation.AV
open BMSZ.AC BMSZ.AC.ClassicalOrbit
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

theorem enveloping_domain (D : LieData) (h : D.Reductive) : NoZeroDivisors D.U := by
  let I := Fin (finrank ℂ D.L)
  let b : Basis I ℂ D.L := finBasis ℂ _
  have hw : Function.Bijective (fun j : Multiset I ↦ (j.toList : Multiset I)) := by
    simp only [Multiset.coe_toList]
    exact Function.bijective_id
  let c := Word.basis b 0 h Multiset.toList hw
  have he (i) : c i = word (D.shifted b 0) i.toList :=
    Word.basis_eq b 0 h Multiset.toList hw i
  constructor
  intro x y e
  by_cases hy : y = 0
  · exact Or.inr hy
  have hi : LinearIndependent ℂ (fun a ↦ c a * y) := by
    refine Word.leading_independent c (fun s ↦ LinearMap.mulLeft ℂ (c s)) ?_ y hy
    intro r s t hd
    change c.coord r (c s * c t) = _
    rw [he,he]
    refine Word.leading_product _ (Word.swap_letters b 0) _ _ ?_ s t hd
    intro a
    rw [← he, Basis.coord_apply, Basis.repr_self_apply]
    by_cases ha : a = r <;> simp [ha]
  left
  have hz : ∑ a ∈ (c.repr x).support, c.repr x a • (c a * y) = 0 := by
    simp_rw [← smul_mul_assoc,← Finset.sum_mul]
    exact (congrArg (· * y) (c.linearCombination_repr x)).trans e
  apply c.repr.injective
  rw [map_zero]
  ext a
  by_cases ha : a ∈ (c.repr x).support
  · exact linearIndependent_iff'.mp hi _ _ hz a ha
  exact not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr ha)

theorem matrix_domain {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) : NoZeroDivisors (data Q).U :=
  enveloping_domain _ (reductive Q)

end BMSZ.Howe.CenterIndex
