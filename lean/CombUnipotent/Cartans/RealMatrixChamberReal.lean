import CombUnipotent.Cartans.RealMatrixChamber

/-! # Chamber models on odd, symplectic, metaplectic and even orthogonal parameters -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable.ChamberModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

variable {t s r k n : ℕ} {A B G : Type} [Fintype A]

section B
open CartanB CartanB.Langlands

def odd {e : B ⊕ G ≃ Axis t s r A} {d : ChoiceOfRoots t s r A}
    (o : Axis t s r A ≃ Fin n) (h : Covariant d) (x : Parameter e d) :
    ChamberModel (Stab x) ((imaginaryChar _ _ _ _).comp (conjugator h x)) where
  t := t
  s := s
  r := r
  A := A
  n := n
  o := o
  q := x.chart
  right := Wreath.block e
  axial := true
  lift := conjugator h x
  square := CartanB.Langlands.square h x
  value _ := CartanD.sign_quat _

end B

section Sp
open CartanSp CartanSp.Langlands

def symplectic {m : Bool} {e : B ⊕ G ≃ Axis t k A} {d : Roots t k A}
    (o : Axis t k A ≃ Fin n) (h : Covariant d) (x : Param m e d) :
    ChamberModel (Stab x) ((imSign _ _ _).comp (conjugator h x)) where
  t := t
  s := k
  r := 0
  A := A
  n := n
  o := o
  q := x.chart
  right := Wreath.block e
  axial := true
  lift w := expand (conjugator h x w)
  square := CartanSp.Langlands.square h x
  value _ := CartanD.sign_quat _

end Sp

section D
open CartanD CartanD.Langlands CartanB.Langlands
variable [Fintype B] [Fintype G]

def orthogonal {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}
    (x : CartanD.Langlands.Parameter e o) :
    ChamberModel (Physical x) (CartanD.Langlands.imaginary x) where
  t := t
  s := s
  r := r
  A := A
  n := n
  o := o
  q := Merge t s r A x.chart
  right := (Wreath.block (e.trans (merge t s r A).symm)).comp (Wreath.joint B G).subtype
  axial := false
  lift w := (physicalLift x w).val
  square w := by
    have h := congrArg (Merge t s r A) (CartanD.Langlands.square x (enlarge x w))
    rw [map_mul,merge_incl,map_mul,merge_block] at h
    exact h
  value _ := rfl

end D

end BMSZ.Counting.Cartans.OrbitTable.ChamberModel
