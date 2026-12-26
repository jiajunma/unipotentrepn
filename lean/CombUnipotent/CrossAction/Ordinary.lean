import CombUnipotent.CrossAction.KLV

/-! # Restriction in Corollary 6.15 and evaluation on the two weight stabilizers -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open Continuation JInduction
attribute [local instance] pairAction

variable {G H L A B C U R S : Type} [Group G] [Group H] [Group L]
  [MulAction G A] [MulAction H B] [MulAction L C] [Finite A] [Finite B] [Finite C]
  {ι : G × H →* L} {m : A × B → C}
  {X : FDRep ℂ G} {Y : FDRep ℂ H} {Z : FDRep ℂ (G × H)}
  {b b' : Basis A ℂ X.V} {p p' : Basis B ℂ Y.V} {t t' : Basis C ℂ Z.V}

/-- The ordinary formula is on the product subgroup even when it has
index two in the full group. -/
theorem ordinary (F : Frames ι m) (h : F.Single)
    (d : KLV (outer (realize X) (realize Y)) (realize Z)
      (b.tensorProduct p) (b'.tensorProduct p') t t' m) :
    Nonempty ((outer (realize X) (realize Y)).Equiv (realize Z)) :=
  d.product (F.single h)

section Wall
variable [Finite G] [Finite H]
  (F : Frames ι m)
  (s : Evaluation (realize X) A U (U → ℂ))
  (r : Evaluation (realize Y) B R (R → ℂ))
  (q : Evaluation (realize Z) C S (S → ℂ))
  (d : KLV (outer (realize X) (realize Y)) (realize Z)
    (b.tensorProduct p) (s.basal.tensorProduct r.basal) t q.basal m)

def wallProduct : WallProduct where
  Wb := G
  Wg := H
  bad := X
  good := Y
  whole := Z
  B := A
  C := B
  T := C
  U := U
  R := R
  S := S
  b := s
  g := r
  t := q
  inc := d.map F.injective
  inj := (d.prop_6_14 F.injective).1
  basal x y := ⟨m (x,y),by
    simpa only [Basis.tensorProduct_apply] using (d.prop_6_14 F.injective).2.2 (x,y)⟩

theorem wall_join : Function.Injective (wallProduct F s r q d).join :=
  (wallProduct F s r q d).injective

end Wall

end BMSZ.Counting.CrossAction
