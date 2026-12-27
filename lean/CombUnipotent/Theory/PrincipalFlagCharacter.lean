import CombUnipotent.Theory.PrincipalFlagSplit

/-! # The half-integral inducing character and the determinant sign on the entire flag -/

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
open Counting Counting.BlockSigns Orbit
open Analysis (Kind)
open GenuineCartan (orientation)
variable {xs : DualPart} {s : Kind}

theorem entry_det (g : minimal D F e) :
    (entry g).det = ∏ i, (diagonal D F e g i).val := by
  let : LinearOrder (Slots b) := LinearOrder.lift' slot slot_injective
  have hu : (entry g).IsUpperTriangular := fun _ _ h ↦ entry_upper g h
  rw [Matrix.det_of_isUpperTriangular hu,← e.prod_comp]
  simp only [diagonal_entry]

theorem sign_det (g : minimal D F e) :
    GLUnitary.signDet _ (D.levi F e (inclusion D F e g)).val = orientation n (diagonal D F e g) := by
  rw [GenuineCartan.orientation_diagonal,GLUnitary.signDet_apply,GLUnitary.signDet_apply]
  change (if 0 < (entry g).det then _ else _) =
    if 0 < (Matrix.diagonal fun i ↦ (diagonal D F e g i).val).det then _ else _
  rw [entry_det,Matrix.det_diagonal]

theorem diagonal_upper (e : Fin n ≃ Slots b) (a : Torus n) :
    FineVogan.coordinates e.symm (GenuineCartan.upper e a) = a := by
  funext i
  apply Units.ext
  rw [FineVogan.coordinates_apply]
  change (GenuineCartan.block e a).val.val (e i) (e i) = _
  rw [GenuineCartan.block_val,Matrix.diagonal_apply_eq,Equiv.symm_apply_apply]

variable (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    {F : Frame C (nb xs s)} {e : Fin (nb xs s) ≃ Slots (bad xs s)}

theorem ordered (g : minimal D F e) :
    FineVogan.ordered D F e h a g =
      SplitVogan.pull (OrthogonalCartan.permutation h a e) (diagonal D F e g) := by
  funext i
  apply Units.ext
  rw [OrthogonalCartan.permutation,SplitVogan.pull_apply,SignedPerm.permute_sign,
    ite_eq_left rfl,SignedPerm.permute_perm,diagonal_entry,FineVogan.ordered,
    MonoidHom.comp_apply,FineVogan.coordinates_apply]
  change _ = entry g (e (e.symm _)) (e (e.symm _))
  rw [Equiv.apply_symm_apply]
  rfl

theorem principal (g : minimal D F e) :
    FineRefine.split D h a F e g =
      SplitVogan.character (splitParam h a)
        (SplitVogan.pull (OrthogonalCartan.permutation h a e) (diagonal D F e g)) := by
  rw [FineVogan.refined,ordered]

end BMSZ.Theory.PrincipalFlag
