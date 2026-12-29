import CombUnipotent.BVDual.Input
import CombUnipotent.BVDual.VarietyBound

/-! # Comparison with the PBW quotient in the matrix realization -/

noncomputable section
namespace BMSZ.Theory.BVDual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalSpace Orbit Orbit.Levi Counting DualPart Module MixedBound GoodOscillator
open scoped Classical

variable {D : LocalData} [LocalAssumptions D] {S : Stage}
  (P : Central.Parameters D S)
  (h : OrbitInput S.rows (root S.sig.kind))
  (u : OrbitFrame S) (v : Realization S.toClassicalGroup S.dirs)

variable (A : P.F.Action S.space.isometryGroup)

/-- The actual filtration, with its multiplication operators in the
given presentation of the enveloping algebra. -/
def symbols : Symbols S where
  W := (PBW v).V
  finite := (PBW v).fg
  generates := (PBW v).span
  layers := filtration (PBW v)
  powers _ := rfl
  index := (coordinates (PBW v)).choose
  onto := (coordinates (PBW v)).choose_spec
  multiply _ := rfl
  natural := defining v
  contains := full_lie v

theorem point_eq (x : End ℂ S.V) : (symbols v).point x = matrixPoint v x := rfl

theorem symbol_criterion (I : TwoSidedIdeal S.R) (p : Moment.Poly (symbols v).W) :
    p • (symbols v).unit ∈ firstTerms (symbols v).layers (I.asIdeal.restrictScalars ℂ) ↔
      observed (PBW v) I p = 0 := by
  exact (Submodule.Quotient.mk_eq_zero
    ((graded_ideal (PBW v) I.asIdeal).restrictScalars ℂ)).symm

theorem locus_eq (I : TwoSidedIdeal S.R) : (symbols v).locus I = variety v I := by
  ext x
  refine and_congr_right fun _ ↦ forall_congr' fun p ↦ ?_
  exact imp_congr (symbol_criterion v I p) Iff.rfl

/-- Specify the two presentations using the same algebra and the same
invariant center. -/
def datum : Datum S where
  pbw := symbols v
  F := P.F
  action := A
  incl := P.input
  χ := P.χ
  eval := P.eval

end BMSZ.Theory.BVDual
