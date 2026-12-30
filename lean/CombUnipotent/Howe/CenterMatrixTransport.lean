import CombUnipotent.Howe.CenterChartTransport
import CombUnipotent.Howe.CenterTriangleTransport

/-!
# The two normalized triangles under change of defining space

Orthogonal coordinates read the first diagonal block and symplectic
coordinates the last. The isometry preserves the ordered entries.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.RootDensity
open GoodOscillator BMSZ.Howe.JointTest BMSZ.AC JAMS
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {S A : ClassicalGroup} {B C : Type} [Ring B] [Ring C] [Algebra ℂ B] [Algebra ℂ C]
  {D : Directions S.G B} {E : Directions A.G C}
  (v : Realization S D) (w : Realization A E)
  {m : ℕ} {f : Family} (b : Adaptation S.space m f) (c : Adaptation A.space m f)

variable (T : Triangle v.tangent (m/2))

def changeTriangle : Triangle w.tangent (m/2) :=
  T.transport (changeChart v w b c) (changeChart_back v w b c)

theorem changeTriangle_matrix (a : MatrixTriangle b (skewElement v) T) :
    MatrixTriangle c (skewElement w) (changeTriangle v w b c T) where
  span := tangent_eq_range w
  upper X := by
    change (changeChart v w b c).symm (skewElement w X) ∈ T.upper ↔ _
    rw [changeChart_symm,changeChart_skew,a.upper,Adaptation.lieChange_entry]
  lower X := by
    change (changeChart v w b c).symm (skewElement w X) ∈ T.lower ↔ _
    rw [changeChart_symm,changeChart_skew,a.lower,Adaptation.lieChange_entry]
  torus X := by
    change (changeChart v w b c).symm (skewElement w X) ∈ T.torus ↔ _
    rw [changeChart_symm,changeChart_skew,a.torus,Adaptation.lieChange_entry]

theorem changeTriangle_read
    (t : (changeTriangle v w b c T).torus) (X : matrixLie A.space)
    (h : skewElement w X = t.val) :
    skewElement v (c.lieChange b X) = (Triangle.back (changeChart v w b c) T.torus t).val := by
  change _ = (changeChart v w b c).symm t.val
  rw [← h,changeChart_symm,changeChart_skew]

theorem changeTriangle_orthogonal (o : Orthogonal S.space m) (r : Orthogonal A.space m)
    (a : OrthogonalChart o (skewElement v) T) :
    OrthogonalChart r (skewElement w) (changeTriangle v w o r T) where
  toMatrixTriangle := changeTriangle_matrix v w o r T a.toMatrixTriangle
  coords t X h i := by
    have u := a.coords _ _ (changeTriangle_read v w o r T t X h) i
    rw [Adaptation.lieChange_entry] at u
    exact u
  rho t := a.rho (Triangle.back (changeChart v w o r) T.torus t)

theorem changeTriangle_symplectic (s : Symplectic S.space m) (r : Symplectic A.space m)
    (a : SymplecticChart s (skewElement v) T) :
    SymplecticChart r (skewElement w) (changeTriangle v w s r T) where
  toMatrixTriangle := changeTriangle_matrix v w s r T a.toMatrixTriangle
  even := a.even
  coords t X h i := by
    have u := a.coords _ _ (changeTriangle_read v w s r T t X h) i
    rw [Adaptation.lieChange_entry] at u
    exact u
  rho t := a.rho (Triangle.back (changeChart v w s r) T.torus t)

end BMSZ.Theory.Paper.Howe
