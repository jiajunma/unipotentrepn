import CombUnipotent.Theory.WavefrontLayers

/-! # The Schmid–Vilonen comparison at one actual graded module -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {C : ClassicalSpace W} {s : Kind} {xs ys : DualPart}
  (O : OrbitRanks V ys) (hs : RowType C s 0)
  (h : ∀ j, j ∈ O.points ↔ j ∈ SignedAt s xs C.gradingSignature)
  (E : Type) [AddCommGroup E] [Module (Poly V) E] [Module ℂ E]
  [IsScalarTower ℂ (Poly V) E] [IsNoetherian (Poly V) E]
  (m : OrbitCycle C xs)

/-- Restrict the comparison theorem to the class of one representation.
Its bounded locus and its class are computed from the graded module. -/
def point : CycleData C xs where
  X := Unit
  bounded := {_x | bounded O E}
  B := layers O hs h E
  ac _ := classes O hs h E
  wf _ := m

theorem open_coefficients (b : bounded O E)
    (sv : (point O hs h E m).SchmidVilonen hs) (j) (hj : j ∈ O.points) :
    RealClasses.encode m j = Weak.multiplicity O E j := by
  have he := (point O hs h E m).compare hs sv (x := ()) b
  change cycles hs xs m = (layers O hs h E).weak (classes O hs h E) at he
  rw [← diagrams_cycles hs,he,coefficient O hs h E j hj b]

end

theorem table (A : InductionStep.ClassicalGroup) (xs : DualPart) (j) :
    j ∈ (orbitRanks A.space xs).points ↔ j ∈ SignedAt A.sig.kind xs A.space.gradingSignature := by
  rw [orbitRanks_mem,indices_iff (kind A)]
  exact ⟨fun ⟨E,h,hz,hc,he⟩ ↦ ⟨E,h,hc,hz,he⟩,fun ⟨E,h,hc,hz,he⟩ ↦ ⟨E,h,hz,hc,he⟩⟩

variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} {F : A.Family U R s xs q} (u : F.Coordinates k)

/-- The adapted middle space has exactly the signed labels of the
smaller group. This works for the empty orbit and for padded lists. -/
theorem source_labels (j) :
    j ∈ (orbitRanks A.space (DualPart.momentDescent xs (q.1+q.2))).points ↔
      j ∈ SignedAt s.dual (DualPart.momentDescent xs (q.1+q.2))
        (flag u).adapted.space.gradingSignature := by
  rw [table,(F.d k).src,F.kind,A.native.matched.signature,F.source,middle_signature]

/-- On the target, the same flag fixes both the shape and the group. -/
theorem target_labels (j) :
    j ∈ (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))).points ↔
      j ∈ SignedAt s.dual (induceComplex s.dual (finrank ℂ u.split.flag)
        (DualPart.momentDescent xs (q.1+q.2))) U.space.gradingSignature := by
  rw [table,(F.d k).tgt,F.kind,doubledOrbit,u.split.rank]

end WavefrontRow
end BMSZ.Theory
