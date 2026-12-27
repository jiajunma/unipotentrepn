import CombUnipotent.Analysis.SharpPowerDual

/-! # The native AN modulus at every point, including both compact factors -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical


open BMSZ.Analysis.Positive BMSZ.Analysis.Positive.ClassicalRoots
open MeasureTheory.Measure
open SectionTen.InductionStep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {B K : Subgroup G} [CompactSpace K] {R : Signature} {n z : ℕ}
  (P : Presentation R B K n z)

def picture : Iwasawa (probability K) := by
  have := P.chart.local_B
  have := P.localG
  have := P.atlas.root.right P.atlas.dg
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact P.iwasawa.picture P.atlas.dg P.chart.db (probability K)

theorem picture_lower (t : Coord R.rank) (ht : t ∈ R.chamber) (k : K) :
    exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) ≤
      (picture P).j (k * ClassicalRoots.axis P.chart t) := by
  have := P.chart.local_B
  exact P.matrix.adjoint.weight_lower P.iwasawa k ht

omit [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [SecondCountableTopology G] [CompactSpace K] in
theorem picture_right {dk : Measure K} (D : Iwasawa dk) (x : G) (l : K) :
    D.j (x * l) = D.j x := by
  rw [D.j_mul,← Subgroup.coe_mul,D.jK,mul_one]

variable (A : ClassicalGroup)

abbrev compactPart := A.matrix.compact
instance compact_part (A : ClassicalGroup) : CompactSpace (compactPart A) :=
  A.native.model.compact

abbrev haarK := probability (compactPart A)

def nativePicture : Iwasawa (haarK A) := by
  have := A.native.model.count
  exact picture A.native.model.presentation

theorem xi_native (x : A.G) :
    (nativePicture A).xi (A.native.cover.proj x) = A.native.profile (A.native.coord x) :=
  (A.native.identify x).symm

theorem native_lower (x : A.G) (k : compactPart A) :
    exp (-rho A.sig.kind.alpha A.sig.kind.beta (A.sig.kind.nu A.sig.dim) (A.native.coord x)) ≤
      (nativePicture A).j (k * A.native.cover.proj x) := by
  have := A.native.model.count
  let X := A.native.model
  obtain ⟨ht,l,r,he⟩ := X.factors (A.native.cover.proj x)
  have h := picture_lower X.presentation (A.native.coord x) (ordered_subset _ ht) (k*l)
  rw [X.axis_eq] at h
  rw [he,← mul_assoc, picture_right,← mul_assoc]
  exact h

end BMSZ.Analysis.Sharp
