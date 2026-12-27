import CombUnipotent.Cartans.RealMatrixGramBasis

/-! # A graded orthonormal basis fixed by real conjugation -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}

namespace RealBasis

open Sum
variable {p q : ℕ}

def sign : Fin p ⊕ Fin q → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

structure Frame (C : ClassicalSpace V) (p q : ℕ) where
  b : Basis (Fin p ⊕ Fin q) ℂ V
  real : ∀ i, C.J (b i) = b i
  grade : ∀ i, C.S (b i) = sign i • b i
  gram : ∀ i j, C.h (b i) (b j) = if i = j then 1 else 0

theorem independent {I : Type} [Fintype I] [DecidableEq I] (f : I → V)
    (hh : ∀ i j, C.h (f i) (f j) = if i = j then 1 else 0) :
    LinearIndependent ℂ f := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h := congrArg (projection C (f i)) ha
  rw [map_zero] at h
  simpa [map_sum,project,hh] using h

theorem exists_frame [FiniteDimensional ℂ V] (he : C.ε = 1) (hd : C.d = 1)
    (hs : C.gradingSignature = (p,q)) : Nonempty (Frame C p q) := by
  obtain ⟨f,hf,hj,hg⟩ := eigenspace he hd 1 (map_one _) p
    (congrArg Prod.fst hs.symm)
  obtain ⟨k,hk,hl,hm⟩ := eigenspace he hd (-1) (by simp) q
    (congrArg Prod.snd hs.symm)
  let a := Sum.elim f k
  have hx (i j) : C.h (f i) (k j) = 0 :=
    (C.H_of_mem_positive (hf i) _).symm.trans (C.H_orthogonal (hf i) (hk j))
  have hh : ∀ i j, C.h (a i) (a j) = if i = j then 1 else 0 := by
    rintro (i|i) (j|j) <;> simp [a,hx,hg,hm]
    rw [← C.h_conj,hx,map_zero]
  have hn : Fintype.card (Fin p ⊕ Fin q) = finrank ℂ V := by
    rw [← C.gradingSignature_sum,hs,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  let b := basisOfLinearIndependentOfCardEqFinrank' a (independent a hh) hn
  have hb : ⇑b = a := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  refine ⟨b,?_,?_,?_⟩ <;> rw [hb]
  · rintro (i|i)
    · exact hj i
    · exact hl i
  · rintro (i|i)
    · exact mem_eigenspace_iff.mp (hf i)
    · exact mem_eigenspace_iff.mp (hk i)
  · exact hh
end RealBasis

end BMSZ.Counting.RealMatrix.Regular
