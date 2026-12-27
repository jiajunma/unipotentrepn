import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionSupport

/-! # Real wavefront labels belong to the compact orbit tables -/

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

namespace Weak
open BMSZ.Orbit.SYD
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}

/-- Every label of the indicated signature and orbit has a representative
in the compact orbit table. -/
theorem table_support {v : SYD.Cycle}
    (h : SYD.Over A.sig.kind xs A.space.gradingSignature v) :
    v.support ⊆ (orbitRanks A.space xs).points := by
  intro j hj
  obtain ⟨E,he,ht,hz,hc⟩ := h j hj
  exact orbitRanks_mem.mpr ((indices_iff (kind A) j).mpr
    ⟨E,ht,hz,fun i ↦ by rw [hc],he⟩)

variable {F : ClassicalGroup.Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

theorem source_table (m : real_source u) :
    (RealClasses.encode m).support ⊆
      (orbitRanks A.space (DualPart.momentDescent xs (q.1+q.2))).points := by
  apply table_support (A := A)
  rw [(F.d k).src,F.kind,A.native.matched.signature,F.source]
  intro j hj
  obtain ⟨E,he,ht,hz,hc⟩ :=
    RealClasses.encode_over ((flag u).adapted.row (row_type (F := F) (k := k))) m j hj
  exact ⟨E,he,ht,hz.trans (middle_signature u),hc⟩

theorem target_table (n : real_target u) :
    (RealClasses.encode n).support ⊆
      (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))).points := by
  apply table_support (A := U)
  rw [(F.d k).tgt,F.kind,doubledOrbit]
  intro j hj
  obtain ⟨E,he,ht,hz,hc⟩ := RealClasses.encode_over (row_type (F := F) (k := k)) n j hj
  exact ⟨E,he,ht,hz,by rw [hc,u.split.rank]⟩

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
