import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Pair relations and a test for the vanishing of first homology -/

noncomputable section

namespace BMSZ.AC.Graph
open scoped Classical

variable {R ι U : Type} [CommRing R] [AddCommGroup U] [Module R U]
  (D : ι → Module.End R U)

/-- Graph boundary in degree one. Only finite sums are used. -/
def first : (ι →₀ U) →ₗ[R] U :=
  Finsupp.lsum R D

/-- A pair contributes Dⱼ u in position i and −Dᵢ u in position j. -/
def second : (ι × ι →₀ U) →ₗ[R] (ι →₀ U) :=
  Finsupp.lsum R fun ij ↦ (Finsupp.lsingle ij.1).comp (D ij.2) -
    (Finsupp.lsingle ij.2).comp (D ij.1)

theorem first_single (i : ι) (u : U) :
    first D (Finsupp.single i u) = D i u :=
  Finsupp.lsum_single _ _ _ _

theorem second_single (i j : ι) (u : U) :
    second D (Finsupp.single (i,j) u) =
      Finsupp.single i (D j u) - Finsupp.single j (D i u) := by
  rw [second,Finsupp.lsum_single]
  rfl

abbrev Relations := (ι →₀ U) ⧸ LinearMap.range (second D)

def pair (i : ι) : U →ₗ[R] Relations D :=
  (LinearMap.range (second D)).mkQ.comp (Finsupp.lsingle i)

theorem pair_relation (i j : ι) (u : U) :
    pair D i (D j u) = pair D j (D i u) := by
  apply sub_eq_zero.mp
  unfold pair
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← map_sub,Finsupp.lsingle_apply,
    Finsupp.lsingle_apply,← second_single]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩

theorem complex (hc : ∀ i j, Commute (D i) (D j)) (z : ι × ι →₀ U) :
    first D (second D z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,zero_add]
  | single ij u =>
    obtain ⟨i,j⟩ := ij
    rw [second_single,map_sub,first_single,first_single,sub_eq_zero]
    exact DFunLike.congr_fun (hc i j).eq u

/-- The contracting step need only be additive. In particular it need not
be linear for the polynomial ring acting on the first tensor factor. -/
theorem exact_of_difference (hc : ∀ i j, Commute (D i) (D j))
    (δ : U →+ Relations D) (hδ : ∀ i u, δ (D i u) = -pair D i u) :
    Function.Exact (second D) (first D) := by
  intro v
  constructor
  · intro hv
    have eq : δ (first D v) = -(LinearMap.range (second D)).mkQ v := by
      clear hv
      induction v using Finsupp.induction_linear with
      | zero => rw [map_zero,map_zero,map_zero,neg_zero]
      | add _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,neg_add]
      | single i u => rw [first_single,hδ]; rfl
    rw [hv,map_zero,eq_comm,neg_eq_zero] at eq
    exact (Submodule.Quotient.mk_eq_zero _).mp eq
  · rintro ⟨z,rfl⟩
    exact complex D hc z

end BMSZ.AC.Graph
