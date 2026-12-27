import CombUnipotent.Cartans.RealMatrixDimension
import CombUnipotent.Cartans.RealMatrixSignedWeights
import CombUnipotent.Cartans.RealMatrixCartan

/-! # Orthogonal Cartans from the dimension of a theta-stable abelian subalgebra -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {U : Type} [AddCommGroup U] [Module ℝ U] {C : ClassicalSpace V}

namespace Toral
variable (F : Toral C U)

theorem rank_le : finrank ℂ F.complexification ≤ finrank ℂ V / 2 := by
  obtain ⟨S,hs,hl,hc⟩ := F.independent
  let _ : Finite S := hl.finite
  let _ := Fintype.ofFinite S
  obtain ⟨u,hu⟩ := generic (F.restrict ∘ F.signs S)
    (F.restrict_injective.comp (F.distinct hl))
  let X := F.op u
  let v (i : F.Letters S) := (F.restrict (F.signs S i)) u
  let b : F.Letters S → X.charpoly.roots.toFinset := fun i ↦ ⟨v i,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots X.charpoly_monic.ne_zero).mpr
      ((hasEigenvalue_iff_isRoot_charpoly _ _).mp (F.occurs hs u i)))⟩
  have hb := Fintype.card_le_of_injective b (fun _ _ h ↦ hu (congrArg Subtype.val h))
  rw [Fintype.card_coe] at hb
  have he := hb.trans (Multiset.toFinset_card_le _)
  rw [← (IsAlgClosed.splits X.charpoly).natDegree_eq_card_roots,
    LinearMap.charpoly_natDegree] at he
  simp only [Letters,Fintype.card_sum,Fintype.card_fin] at he
  rw [Nat.card_eq_fintype_card] at hc
  omega

variable [FiniteDimensional ℝ U] (hf : Function.Injective F.op)
  (hr : finrank ℂ V / 2 ≤ finrank ℝ U)

include hf hr in
theorem full : F.FullRank := by
  unfold FullRank
  exact F.rank_le.antisymm ((F.rank hf).symm ▸ hr)

include hf hr in
theorem generic_centralizer :
    ∃ R : Element C, R.op ∈ Set.range F.op ∧
      centralizer C (Set.range F.op) = centralizer C {R.op} := by
  obtain ⟨_,_,Z,hZ⟩ := F.weight_family (F.full hf hr)
  rw [← hZ]
  exact Z.centralizer

variable (he : C.ε = 1) (hd : C.d = 1) {p q : ℕ} (hs : C.gradingSignature = (p,q))

include hf hr he hd hs in
theorem even (hp : Even (p+q)) :
    ∃! x : CartanD.Shape p q, TypeD (centralizer C (Set.range F.op)) C x := by
  obtain ⟨R,_,hR⟩ := F.generic_centralizer hf hr
  rw [hR]
  exact R.even he hd hs hp

include hf hr he hd hs in
theorem odd (hp : _root_.Odd (p+q)) :
    ∃! x : CartanB.Cartan p q, TypeB (centralizer C (Set.range F.op)) C x := by
  obtain ⟨R,_,hR⟩ := F.generic_centralizer hf hr
  rw [hR]
  exact R.odd he hd hs hp
end Toral

end BMSZ.Counting.RealMatrix.Regular
