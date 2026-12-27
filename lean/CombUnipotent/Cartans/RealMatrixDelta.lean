import CombUnipotent.Cartans.RealMatrixImaginary
import CombUnipotent.Cartans.RealMatrixBSignature

/-! # The imaginary shift computed from the Cartan decomposition -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Imaginary
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines RealTorus FormData CartanB.Langlands CartanB.Langlands.Chamber
attribute [local instance] oddDecidable
variable {t s r n : ℕ} {A : Type} [DecidableEq A] [Fintype A]
  (pos : Bool) (o : Axis t s r A ≃ Fin n) (q : SignedPerm (Axis t s r A))

theorem pair_absent (j : Fin t) (b : Bool) :
    (odd t s r A pos).root (inl (member j false b)) (inl (member j true b)) ∉
      (odd t s r A pos).space.k := by
  let D := odd t s r A pos
  intro hk
  have hz := Submodule.disjoint_def.mp D.space.cartan_disjoint _ hk (pair pos j b)
  exact D.root_ne (by simp [member]) hz

def compactOnPair (j : Fin t) : ℤ :=
  if (odd t s r A pos).root (inl (member j false false)) (inl (member j true false)) ∈
    (odd t s r A pos).space.k then (Chamber.paired o q j).val else 0

def compactOnPlane (k : Plane s r) : ℤ :=
  let D := odd t s r A pos
  (if D.root (inl (circle k false)) (inr ()) ∈ D.space.k then
      (CartanB.unitSign q (plane k)).val else 0) +
    ∑ l ∈ univ.erase k,
      ((if D.root (inl (circle k false)) (inl (circle l false)) ∈ D.space.k then
        (direction o q true (plane k) (plane l)).val else 0) +
       (if D.root (inl (circle k false)) (inl (circle l true)) ∈ D.space.k then
        (direction o q false (plane k) (plane l)).val else 0))

theorem compactOnPair_eq (j : Fin t) : compactOnPair pos o q j = 0 :=
  ite_eq_right (pair_absent pos j false)

theorem compactOnPlane_eq (k : Plane s r) :
    compactOnPlane pos o q k = Chamber.compact o q pos k := by
  unfold compactOnPlane Chamber.compact
  dsimp only
  rw [← sum_erase_add _ (fun l : Plane s r ↦ if k.isRight = l.isRight then
    two o q (plane k) (plane l) else 0) (mem_univ k)]
  have hz : two o q (plane k) (plane k) = 0 := by simp [two_eq,before]
  rw [hz,ite_self,add_zero]
  congr 1
  · exact if_congr (short pos k false).1 rfl rfl
  · apply sum_congr rfl
    intro l hl
    have hn := (mem_erase.mp hl).1.symm
    simp only [(long (t := t) (A := A) pos k l false false hn).1,
      (long (t := t) (A := A) pos k l false true hn).1,two]
    by_cases h : k.isRight = l.isRight <;> simp [h]

def fromSpace (pos : Bool) (o : Axis t s r A ≃ Fin n) : ChoiceOfRoots t s r A :=
  fun f ↦ { Chamber.roots o pos f with
    compactPair := compactOnPair pos o f
    compact := compactOnPlane pos o f }

theorem fromSpace_eq : fromSpace pos o = Chamber.roots o pos := by
  funext f
  have hp : compactOnPair pos o f = fun _ ↦ 0 := funext (compactOnPair_eq pos o f)
  have hc : compactOnPlane pos o f = Chamber.compact o f pos := funext (compactOnPlane_eq pos o f)
  rw [fromSpace,hp,hc]
  rfl

theorem fromSpace_covariant : Covariant (fromSpace pos o) := by
  rw [fromSpace_eq]
  exact Chamber.covariant _ _

end BMSZ.Counting.RealMatrix.Imaginary
