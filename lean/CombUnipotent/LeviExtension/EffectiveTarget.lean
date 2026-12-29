import CombUnipotent.LeviExtension.EffectiveColumns
import Mathlib.RingTheory.FiniteType

/-! # A finite presentation of the target coefficient algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


variable {G S X : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup X] [Module ℂ X]
  [FiniteDimensional ℂ X] (u : G → S ⊗[ℂ] X) (c d : S)

/-- The entries of the total matrix and the two scalar parameters. -/
def generators : Fin (finrank ℂ X) ⊕ Bool → G → S :=
  Sum.elim (fun i g ↦ read ((Module.finBasis ℂ X).coord i) (u g))
    (fun i _ ↦ if i then c else d)

def target : Subalgebra ℂ (G → S) :=
  Algebra.adjoin ℂ (Set.range (generators u c d))

theorem target_finite : Algebra.FiniteType ℂ (target u c d) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

theorem first_mem : (fun _ : G ↦ c) ∈ target u c d :=
  Algebra.subset_adjoin ⟨Sum.inr true,rfl⟩

theorem second_mem : (fun _ : G ↦ d) ∈ target u c d :=
  Algebra.subset_adjoin ⟨Sum.inr false,rfl⟩

theorem inside_target : inside (target u c d) u := by
  intro l
  let b := Module.finBasis ℂ X
  have h (g : G) :
      read l (u g) = ∑ i, algebraMap ℂ S (l (b i)) * read (b.coord i) (u g) := by
    conv_lhs => rw [expand b (u g),map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [read_pure,Algebra.smul_def]
  simp only [h,← Finset.sum_fn]
  apply Subalgebra.sum_mem
  intro i _
  exact (target u c d).mul_mem ((target u c d).algebraMap_mem (l (b i)))
    (Algebra.subset_adjoin ⟨Sum.inl i,rfl⟩)

end BMSZ.Theory.LeviExtension.Effective
