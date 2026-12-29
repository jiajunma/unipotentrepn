import CombUnipotent.Howe.HarishReal

/-! # An indexed Harish-Chandra center constructed from the defining space -/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.RootDensity
open GoodOscillator BMSZ.Howe.JointTest BMSZ.AC JAMS
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B] {D : Directions S.G B}
  (v : Realization S D) {n : ℕ} {f : Family} (b : Adaptation S.space n f)

variable (a : Adaptation S.space S.sig.dim f)

def matrixIndex (hc : Family.classicalSize f S.sig.dim) :
    Center S.sig (f.invariants S.sig.dim) B where
  incl z := (matrixComparison v a).symm z.val
  value := Family.listValue
  separates z w h := by rw [Family.listValue_separates hc z w h]

theorem matrixIndex_range (hc : Family.classicalSize f S.sig.dim) :
    Set.range (matrixIndex v a hc).incl = (realInvariants v : Set B) := by
  ext x
  change (∃ z : f.invariants S.sig.dim, (matrixComparison v a).symm z.val = x) ↔
    x ∈ realInvariants v
  rw [← matrixComparison_fixed v a]
  constructor
  · rintro ⟨z,rfl⟩
    rw [AlgEquiv.apply_symm_apply]
    exact z.prop
  intro h
  exact ⟨⟨_,h⟩,(matrixComparison v a).symm_apply_apply _⟩

def matrixHarish (hc : Family.classicalSize f S.sig.dim) :
    v.HarishChandra (matrixIndex v a hc) where
  toFullCenter := chartFullCenter v (matrixIndex_range v a hc)
  roots := realTriangle v a (Family.readingOrder f S.sig.dim)
  evaluations l hl := by
    let F := Family.matrixEvaluations (Family.readingOrder f S.sig.dim) l hc
    let e := (matrixComparison v a).symm
    let k := matrixComparison_tangent v a
    refine ⟨F.transport e k,fun z ↦ ?_,fun z ↦ ?_⟩
    · exact (F.transport_forward e k z.val).trans (Family.forward_invariant hc l hl z)
    exact (F.transport_backward e k z.val).trans (Family.backward_invariant hc l hl z)

theorem realTriangle_orthogonal (o : Orthogonal S.space n) :
    OrthogonalChart o (skewElement v) (realTriangle v o first) where
  toMatrixTriangle := realTriangle_matrix v o first
  coords := realTriangle_read v o first
  rho t := Family.first_rho (Triangle.back (matrixComparison v o).symm
    (Family.matrixTriangle .orthogonal (@first n)).torus t)

theorem realTriangle_symplectic (s : Symplectic S.space n) (h : Even n) :
    SymplecticChart s (skewElement v) (realTriangle v s last) where
  toMatrixTriangle := realTriangle_matrix v s last
  even := h
  coords := realTriangle_read v s last
  rho t := Family.last_rho h (Triangle.back (matrixComparison v s).symm
    (Family.matrixTriangle .symplectic (@last n)).torus t)

theorem matrixHarish_standard (hc : Family.classicalSize f S.sig.dim)
    (e : family S.sig.kind = f) :
    StandardCenter (matrixHarish v a hc) := by
  refine ⟨?_,rfl⟩
  rw [NormalizedChart,e]
  rcases hc with rfl|⟨rfl,h⟩
  · rw [ite_eq_left rfl]
    exact ⟨a,realTriangle_orthogonal v a⟩
  rw [ite_eq_right (by decide)]
  exact ⟨a,realTriangle_symplectic v a h⟩

end BMSZ.Theory.Paper.Howe
