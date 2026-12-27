import CombUnipotent.Theory.MixedParameterVerified
import CombUnipotent.CountingProof.Isotropic

/-! # An isotropic flag on the specified real form -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

open Module

variable {D : LocalData} [LocalAssumptions D] {M : Models} (b : Catalog D M) (k : Key)

/-- The flag for the actual parabolic, measured in complex dimension. -/
structure Flag where
  P : Submodule ℂ (model b k).base.V
  iso : Isotropic (model b k).base.space P
  dim : finrank ℂ P = nb k.xs k.s

omit [LocalAssumptions D] in
theorem signature : (model b k).base.space.gradingSignature = k.z :=
  (model b k).base.native.matched.signature.trans (model b k).signs

theorem row_type : RowType (model b k).base.space k.s 0 := by
  have e := InductionFrame.row_type (stage b k false)
  rw [kind] at e
  exact e

theorem flag_iff : Nonempty (Flag b k) ↔ Fits k.xs k.s k.z := by
  rw [fits_iff_isotropic k.orbit (row_type b k) (signature b k)]
  exact ⟨fun ⟨p⟩ ↦ ⟨p.P,p.iso,p.dim⟩,fun ⟨P,h,e⟩ ↦ ⟨P,h,e⟩⟩

namespace Flag
variable {b k} (p : Flag b k)

def choose (h : Fits k.xs k.s k.z) : Flag b k := ((flag_iff b k).mpr h).some

include p in
theorem fits : Fits k.xs k.s k.z := (flag_iff b k).mp ⟨p⟩

omit [LocalAssumptions D] in
theorem middle : p.iso.adapted.space.gradingSignature = reduced k.xs k.s k.z :=
  middle_signature (signature b k) p.iso p.dim

theorem row : RowType p.iso.adapted.space k.s 0 :=
  p.iso.adapted.row (row_type b k)

end Flag

end BMSZ.Theory.MixedParameter
