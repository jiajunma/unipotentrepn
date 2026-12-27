import CombUnipotent.Cartans.RealMatrixCounts
import CombUnipotent.Cartans.RealMatrixBSignature

/-! # Distinct standard type B and type D Cartans are not real conjugate -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Change
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines RealTorus FormData

theorem self_conjugate {I : Type} [Fintype I] (D : FormData I) (S : Set (I → ℂ)) :
    conjugate D D S S :=
  ⟨LinearEquiv.refl _ _,fun _ _ ↦ rfl,fun _ ↦ rfl,fun z hz ↦ ⟨z,hz,fun _ ↦ rfl⟩,
    fun z hz ↦ ⟨z,hz,fun _ ↦ rfl⟩⟩

variable {p q : ℕ}

namespace OddCartan
open CartanB (Cartan)
open CartanB.Langlands (standard)
attribute [local instance] oddDecidable

def diagonal (x : Cartan p q) := augmented x.t (CartanB.compact p q x).s
    (CartanB.compact p q x).r (Fin x.a)

theorem distinct (x y : Cartan p q) :
    conjugate (standard x) (standard y) (diagonal x) (diagonal y) ↔ x = y := by
  constructor
  · intro h
    obtain ⟨ht,ha,hc⟩ := invariants (standard x) (standard y) (separate_odd _ _ _ _)
      (separate_odd _ _ _ _) h
    rw [odd_card,odd_card,Fintype.card_fin,Fintype.card_fin] at ht
    rw [standard,standard,split_count_odd,split_count_odd,Fintype.card_fin,Fintype.card_fin] at ha
    rw [standard,standard,compact_count_odd,compact_count_odd] at hc
    exact Cartan.ext (by omega) (by omega)
  · rintro rfl
    exact self_conjugate _ _

end OddCartan

namespace EvenCartan
open CartanD

abbrev standard (x : Shape p q) := paired x.pairs x.s x.r (Fin x.split)

theorem signature (x : Shape p q) : (standard x).space.gradingSignature = (p,q) := by
  rw [standard,paired_signature,Fintype.card_fin,x.pos,x.neg]

def diagonal (x : Shape p q) := torus x.pairs x.s x.r (Fin x.split)

theorem distinct (x y : Shape p q) :
    conjugate (standard x) (standard y) (diagonal x) (diagonal y) ↔ x = y := by
  constructor
  · intro h
    obtain ⟨_,ha,hc⟩ := invariants (standard x) (standard y) (separate _ _ _ _)
      (separate _ _ _ _) h
    rw [standard,standard,split_count,split_count,Fintype.card_fin,Fintype.card_fin] at ha
    rw [standard,standard,compact_count,compact_count] at hc
    have hxp := x.pos
    have hxn := x.neg
    have hyp := y.pos
    have hyn := y.neg
    exact Shape.ext (by omega) (by omega) (by omega) (by omega)
  · rintro rfl
    exact self_conjugate _ _

end EvenCartan

end BMSZ.Counting.RealMatrix.Change
