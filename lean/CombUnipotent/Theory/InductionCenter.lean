import CombUnipotent.Theory.InductionParameter

/-! # The normalized Harish-Chandra evaluation for mixed parity -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen.InductionStep.Neutral

namespace InductionParameter
variable {xs : DualPart} {s : Kind}

theorem square_abs (x : ℤ) :
    ((x : ℂ)/2)^2 = ((x.natAbs : ℂ)/2)^2 := by
  cases x with
  | ofNat n => simp
  | negSucc n => rw [show Int.natAbs (Int.negSucc n) = n+1 from rfl,
    show Int.negSucc n = -((n+1 : ℕ) : ℤ) from rfl,Int.cast_neg,Int.cast_natCast,neg_div,neg_sq]

theorem squared (l : List ℤ) :
    (Center.point l).map (· ^ 2) = (l.map Int.natAbs).map (fun k : ℕ ↦ ((k : ℂ)/2)^2) := by
  simp only [Center.point,List.map_map]
  exact List.map_congr_left (fun x _ ↦ square_abs x)

theorem same_squares (h : DualOrbit xs (root s)) :
    ((Center.point (combined xs s)).map (· ^ 2)).Perm
      ((Center.point (values xs)).map (· ^ 2)) := by
  rw [squared,squared,abs_values]
  exact (absolute h).map _

/-- The concatenation used for normalized parabolic induction.
One linear copy supplies all weights, positive and negative. -/
def spectral (xs : DualPart) (s : Kind) : List ℂ :=
  Center.point ((bad xs s).flatMap spectrum) ++ Center.point (values (good xs s))

theorem permutation (h : DualOrbit xs (root s)) :
    ((spectral xs s).map (· ^ 2)).Perm ((Center.point (values xs)).map (· ^ 2)) := by
  have H := same_squares h
  rw [combined,Center.point,List.map_append] at H
  exact ((List.perm_append_comm).map _).trans H

theorem rank (h : DualOrbit xs (root s)) : (spectral xs s).length = xs.sum / 2 := by
  simpa [Center.point] using (permutation h).length_eq

theorem central (h : DualOrbit xs (root s)) (S : Stage) :
    S.center.eval (spectral xs s) = S.center.character xs := by
  funext z
  exact congrArg (S.center.value z) (Multiset.coe_eq_coe.mpr (permutation h))

end InductionParameter

open _root_.ILS FinalTwist MeasureTheory
open Analysis.StarExact Analysis.QuotientDual Topology

variable {D : LocalData} [LocalAssumptions D] {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}

namespace AmbientInduction
variable (b : AmbientInduction D C h z L)

/-- Scalar action of the center as computed from the two inducing
infinitesimal characters by the normalized Harish-Chandra map. -/
def LeviCharacter : Prop :=
  ∀ a, Infinitesimal (b.block.reg _ (b.cw a)).d b.stage.center.incl
    (b.stage.center.eval (InductionParameter.spectral xs s))

omit [LocalAssumptions D] in
theorem central (H : b.LeviCharacter) (a : L.model.U × C.Residual xs s z) :
    Infinitesimal (b.block.reg _ (b.cw a)).d b.stage.center.incl
      (b.stage.center.character b.stage.rows) := by
  rw [b.rows,← InductionParameter.central h]
  exact H a

end AmbientInduction

end BMSZ.Theory
