import CombUnipotent.Theory.PrincipalFlagRecognition
import CombUnipotent.Theory.OrthogonalCartanRefined
import CombUnipotent.Theory.GenuineCartanRefined

/-! # The full defining matrices at the orthogonal and metaplectic stages -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n r : ℕ} {b : DualPart}
variable {D : Model C G} {F : Frame C n} {e : Fin n ≃ Slots b}

def ordinary (B : OrthogonalCartan.Basis F r) : Adapted F r where
  u := (OrthogonalCartan.witt n r).trans B.u
  c := 2
  nonzero := two_ne_zero
  inl := B.inl
  pair x z := by
    rw [B.inl,LinearEquiv.trans_apply,B.hB,OrthogonalCartan.witt_form]
    simp [OrthogonalCartan.pair]

def discard (n : ℕ) : Planes n 0 ≃ₗ[ℂ] GenuineCartan.Plane n where
  toFun := Prod.fst
  invFun x := (x,0)
  left_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def genuine (B : GenuineCartan.Basis F) : Adapted F 0 where
  u := (discard n).trans B.u
  c := 1
  nonzero := one_ne_zero
  inl := B.inl
  pair x z := by
    rw [B.inl,LinearEquiv.trans_apply,B.hB]
    change x ⬝ᵥ z.1.2 - (0 : Coord n) ⬝ᵥ z.1.1 = 1 * (x ⬝ᵥ z.1.2)
    simp

open Analysis.SectionTen.InductionStep
open FineMatrix.Native (restricted full character)
variable {n r : ℕ} {b : DualPart} {S : ClassicalGroup}
    {F : Frame S.space n} {e : Fin n ≃ Slots b}

theorem ordinary_unipotent (B : OrthogonalCartan.Basis F r) (hr : r ≤ 1)
    (g : minimal (restricted S) F e) :
    IsNilpotent (((restricted S).act g.val).val.toLinearMap - 1) ↔
      diagonal (restricted S) F e g = 1 :=
  (ordinary B).unipotent g hr g.val.property

theorem genuine_det (B : GenuineCartan.Basis F) (g : minimal (full S) F e) :
    LinearMap.det ((full S).act g.val).val.toLinearMap = 1 := by
  rw [(genuine B).det g (Nat.zero_le _)]
  simp

theorem genuine_unipotent (B : GenuineCartan.Basis F) (g : minimal (full S) F e) :
    IsNilpotent (((full S).act g.val).val.toLinearMap - 1) ↔ diagonal (full S) F e g = 1 :=
  (genuine B).unipotent g (Nat.zero_le _) (genuine_det B g)

end BMSZ.Theory.PrincipalFlag
