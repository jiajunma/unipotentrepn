import CombUnipotent.Cartans.RealMatrixIndependent
import CombUnipotent.Cartans.RealMatrixOddWeight

/-! # Counting the separate natural weights from the Cartan rank -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {U : Type} [AddCommGroup U] [Module ℝ U] {C : ClassicalSpace V}

namespace Toral
variable (F : Toral C U)

open Sum
variable {S : Set F.Dual}

omit [FiniteDimensional ℂ V] in
theorem not_opposite (h : LinearIndependent ℂ (Subtype.val : S → F.Dual)) (i j : S) :
    i.val ≠ -j.val := by
  intro he
  by_cases hi : j = i
  · rw [hi] at he
    apply h.ne_zero i
    apply LinearMap.ext
    intro x
    exact neg_eq_self.mp (congrArg (fun f : F.Dual ↦ f x) he.symm)
  apply h.notMem_span i
  rw [he]
  exact Submodule.neg_mem _ (Submodule.subset_span ⟨j,hi,rfl⟩)

abbrev Letters (S : Set F.Dual) := (S ⊕ S) ⊕ Fin (finrank ℂ V % 2)

def signs (S : Set F.Dual) : F.Letters S → F.Dual
  | inl (inl i) => i.val
  | inl (inr i) => -i.val
  | inr _ => 0

omit [FiniteDimensional ℂ V] in
theorem distinct (h : LinearIndependent ℂ (Subtype.val : S → F.Dual)) :
    Function.Injective (F.signs S) := by
  rintro ((i|i)|i) ((j|j)|j) he
  · rw [Subtype.ext (show i.val = j.val from he)]
  · exact (F.not_opposite h i j he).elim
  · exact (h.ne_zero i he).elim
  · exact (F.not_opposite h j i he.symm).elim
  · rw [Subtype.ext (neg_injective (show -i.val = -j.val from he))]
  · exact (h.ne_zero i (neg_eq_zero.mp he)).elim
  · exact (h.ne_zero j he.symm).elim
  · exact (h.ne_zero j (neg_eq_zero.mp he.symm)).elim
  · have he : i = j := Fin.ext (by omega)
    rw [he]

theorem occurs (h : S ⊆ F.weights) (u : U) (i : F.Letters S) :
    (F.op u).HasEigenvalue (F.restrict (F.signs S i) u) := by
  rcases i with (i|i)|i
  · obtain ⟨x,hx,he⟩ := h i.property
    exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (he (F.lift u)),hx⟩
  · obtain ⟨x,hx,he⟩ := h i.property
    have hp := F.opposite u (i.val (F.lift u)) x (he (F.lift u))
    exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hp,K_ne hx⟩
  · exact zero_weight (F.skew u) (Nat.odd_iff.mpr (by have := i.isLt; omega))

def FullRank : Prop := finrank ℂ F.complexification = finrank ℂ V / 2

theorem weight_family (hr : F.FullRank) : ∃ (S : Set F.Dual) (inst : Fintype S),
    let _ := inst
    ∃ Z : Family C U (F.Letters S), Z.op = F.op := by
  obtain ⟨S,hs,hl,hc⟩ := F.independent
  let _ : Finite S := hl.finite
  let _ := Fintype.ofFinite S
  have he : Fintype.card (F.Letters S) = finrank ℂ V := by
    rw [Nat.card_eq_fintype_card] at hc
    unfold FullRank at hr
    simp only [Letters,Fintype.card_sum,Fintype.card_fin]
    omega
  exact ⟨S,inferInstance,⟨F.op,F.skew,F.real,F.abelian,F.stable,F.restrict ∘ F.signs S,
    F.restrict_injective.comp (F.distinct hl),F.occurs hs,he⟩,rfl⟩

end Toral

end BMSZ.Counting.RealMatrix.Regular
