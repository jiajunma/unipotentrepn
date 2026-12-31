import CombUnipotent.LeviExtension.PencilColumnRank
import CombUnipotent.LeviExtension.PencilShortSplit
import CombUnipotent.LeviExtension.PencilPlaneSign
import CombUnipotent.LeviExtension.PencilPlaneDiagonal
import CombUnipotent.LeviExtension.PencilDoubleWitness
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The zero pencil gives the required normalized column -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V)

/-- The zero pencil gives the required normalized column. -/
theorem pencil_column_normalized (he : Q.ε = 1) (hd : Q.d = 1) (hg : Q.gradingSignature = (1, 1)) : ∃ (A : End ℂ V) (u v : V), A ∈ Q.p ∧ A u = u ∧ A v = -v ∧ Q.S u = v ∧ Q.B u u = 0 ∧ Q.B v v = 0 ∧ Q.B u v = 1 := by
  have hg' : (finrank ℂ (Q.S.eigenspace 1), finrank ℂ (Q.S.eigenspace (-1))) = (1, 1) := hg
  have h1 : finrank ℂ (Q.S.eigenspace 1) = 1 := congrArg Prod.fst hg'
  have hneg1 : finrank ℂ (Q.S.eigenspace (-1)) = 1 := congrArg Prod.snd hg'
  have hk1 : finrank ℂ (Q.kernelEndPiece (0 : End ℂ V) 0 1) = 1 :=
    (pencil_column_rank Q 1).trans h1
  have hkn : finrank ℂ (Q.kernelEndPiece (0 : End ℂ V) 0 (-1)) = 1 :=
    (pencil_column_rank Q (-1)).trans hneg1
  have hp : 0 < finrank ℂ (Q.kernelEndPiece (0 : End ℂ V) 0 1) := by
    simp [hk1]
  have hn : 0 < finrank ℂ (Q.kernelEndPiece (0 : End ℂ V) 0 (-1)) := by
    simp [hkn]
  obtain ⟨u, v, hTu, hTv, hs, hu, hv, huv⟩ :=
    pencil_short_split (Q := Q) (T := (0 : End ℂ V)) he hd Q.p.zero_mem hp hn
  let A := ((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V)
  have hA : A ∈ Q.p := pencil_plane_sign (Q := Q) u v he hd hs
  have hdiag : A u = u ∧ A v = -v :=
    pencil_plane_diagonal (Q := Q) u v he hu hv huv
  exact ⟨A, u, v, hA, hdiag.1, hdiag.2, hs, hu, hv, huv⟩

end BMSZ.Theory.LeviExtension.Effective
