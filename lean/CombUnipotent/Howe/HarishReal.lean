import CombUnipotent.Howe.HarishGroup
import CombUnipotent.Howe.CenterChartCatalog
import CombUnipotent.Theory.JAMSSignatureSizes

/-! # The actual tangent algebra and the matrix convention in a real chart -/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.RootDensity
open GoodOscillator BMSZ.Howe.JointTest BMSZ.AC JAMS
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B] {D : Directions S.G B}
  (v : Realization S D) {n : ℕ} {f : Family} (b : Adaptation S.space n f)

def matrixComparison : B ≃ₐ[ℂ] f.U n :=
  (complexChart v).trans b.columnEnvelope

theorem matrixComparison_axis (X : matrixLie S.space) :
    matrixComparison v b (skewElement v X) = Family.matrixLetter f n (b.matrixAxis X) := by
  change b.columnEnvelope (complexChart v (skewElement v X)) = _
  rw [chart_skew,Adaptation.columnEnvelope_gen]
  rfl

theorem matrixComparison_tangent (x : B) :
    x ∈ v.tangent ↔ matrixComparison v b x ∈ LinearMap.range (Family.matrixLetter f n) := by
  rw [tangent_eq_range]
  constructor
  · rintro ⟨X,rfl⟩
    exact ⟨_,(matrixComparison_axis v b X).symm⟩
  rintro ⟨Y,he⟩
  obtain ⟨X,rfl⟩ := b.matrixAxis_bijective.2 Y
  exact ⟨X,(matrixComparison v b).injective ((matrixComparison_axis v b X).trans he)⟩

theorem matrixComparison_fixed (x : B) :
    matrixComparison v b x ∈ f.invariants n ↔ x ∈ realInvariants v :=
  b.columnEnvelope_fixed _

def realTriangle (j : Fin (n/2) → Fin n) : Triangle v.tangent (n/2) :=
  (Family.matrixTriangle f j).transport (matrixComparison v b).symm (matrixComparison_tangent v b)

theorem realTriangle_matrix (j : Fin (n/2) → Fin n) :
    MatrixTriangle b (skewElement v) (realTriangle v b j) where
  span := tangent_eq_range v
  upper X := by
    change matrixComparison v b (skewElement v X) ∈ (Family.matrixTriangle f j).upper ↔ _
    rw [matrixComparison_axis,Family.matrixTriangle_upper]
    rfl
  lower X := by
    change matrixComparison v b (skewElement v X) ∈ (Family.matrixTriangle f j).lower ↔ _
    rw [matrixComparison_axis,Family.matrixTriangle_lower]
    rfl
  torus X := by
    change matrixComparison v b (skewElement v X) ∈ (Family.matrixTriangle f j).torus ↔ _
    rw [matrixComparison_axis,Family.matrixTriangle_torus]
    rfl

theorem realTriangle_read (j : Fin (n/2) → Fin n) (t : (realTriangle v b j).torus)
    (X : matrixLie S.space) (h : skewElement v X = t.val) (i : Fin (n/2)) :
    (realTriangle v b j).coordinates t i = b.entry X.val (j i) (j i) := by
  let T := Family.matrixTriangle f j
  let u := Triangle.back (matrixComparison v b).symm T.torus t
  have he : Family.matrixLetter f n (b.matrixAxis X) = u.val := by
    change _ = matrixComparison v b t.val
    rw [← h,matrixComparison_axis]
  exact Family.matrixTriangle_read f j u (b.matrixAxis X) he i

end BMSZ.Theory.Paper.Howe
