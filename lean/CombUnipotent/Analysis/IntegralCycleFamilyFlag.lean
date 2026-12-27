import CombUnipotent.Analysis.IntegralCycleFamilyParameters
import CombUnipotent.Analysis.IntegralInducedFamily
import CombUnipotent.Analysis.OpenCellCompactFrameFamily
import CombUnipotent.MYD.MarkedProductSupport

/-! # The real orbit classes of the actual inducing flag -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open BMSZ.Orbit.SYD Isotropic

variable {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}

/-- Normalizing the column list accounts for possible trailing zero
columns, including the second descent of a one-column orbit. -/
theorem over_class (hv : v ∈ fibreSpan s xs q) : SYD.Over s xs q (MYD.forget v) := by
  unfold fibreSpan at hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨E,ht,hc,hs,rfl⟩ := hz
    rw [forget_generator]
    intro i hi
    have h : i = SYD.point E.unmark := by simpa [SYD.basis] using hi
    obtain ⟨D,ht',hc',he⟩ := BMSZ.MarkedCount.normalize ht.signed hc
    exact ⟨D,he.trans h.symm,ht',(fc_sig_congr he).2.trans hs,hc'⟩
  | zero => simp [SYD.Over]
  | add y z _ _ hy hz =>
    rw [map_add]
    intro i hi
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with h|h
    · exact hy i h
    exact hz i h
  | smul a y _ hy =>
    rw [map_smul]
    exact fun i hi ↦ hy i (Finsupp.support_smul hi)

variable {A U R : ClassicalGroup} {F : ClassicalGroup.Family A U R s xs q}
  {k : Cases s xs} (u : F.Coordinates k)

theorem flag : Isotropic U.space u.split.flag := ⟨u.split.stable,u.split.null⟩

include F k in
theorem row_type : RowType U.space s.dual 0 := by
  have e := (F.d k).tgt.trans (congrArg Kind.dual (F.kind k))
  rw [← e]
  constructor <;> rw [U.native.matched.d]
  · cases h : U.sig.kind <;>
      simp [Polar.Lie.grading,h,oddFree]
  rw [U.native.matched.eps]
  cases h : U.sig.kind <;>
    simp [Polar.Lie.grading,Polar.Lie.sign,Polar.Lie.diagonal,h,quaternionic]

theorem middle_signature : (flag u).adapted.space.gradingSignature = q := by
  have he := (flag u).signature
  rw [U.native.matched.signature,F.final,u.split.rank] at he
  exact add_right_cancel he.symm

abbrev real_source :=
  OrbitCycle (flag u).adapted.space (DualPart.momentDescent xs (q.1+q.2))

def source_classes (v : MarkedCycle) : real_source u :=
  RealClasses.decode (MYD.forget v)

theorem source_encoding (hv : v ∈ fibreSpan s.dual
    (DualPart.momentDescent xs (q.1+q.2)) q) :
    RealClasses.encode (source_classes u v) = MYD.forget v := by
  apply RealClasses.encode_decode ((flag u).adapted.row (row_type (F := F) (k := k)))
  rw [middle_signature]
  exact over_class hv

/-- The isotropic flag used by the open-cell section model also
determines the source and target real orbit sets in Proposition 9.5. -/
theorem source_unique (hv : v ∈ fibreSpan s.dual
    (DualPart.momentDescent xs (q.1+q.2)) q) (m : real_source u) :
    RealClasses.encode m = MYD.forget v ↔ m = source_classes u v :=
  ⟨fun h ↦ RealClasses.encode_injective (h.trans (source_encoding u hv).symm),
    fun h ↦ h.symm ▸ source_encoding u hv⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
