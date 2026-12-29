import CombUnipotent.Howe.CompactDiagram

/-!
# A compact painted target has zero-dimensional predecessor

The orthogonal shift and the balanced extra box are included in
the calculation. In type D* compactness also permits dimension two.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
open DualPart Orbit.SYD Counting _root_.Quaternionic

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))

theorem source_size :
    (SourceGroup p).sig.dim = orbitDim xs (root p.kind.dual) := by
  rw [SourceGroup,← p.dual,painted_signature]
  exact (GoodParameter.paintedForm p.tail).dimension

theorem target_size :
    (TargetGroup p).sig.dim = orbitDim (x :: xs) (root p.kind) := by
  rw [TargetGroup,painted_signature]
  exact (GoodParameter.paintedForm p).dimension

theorem source_columns :
    (SourceGroup p).sig.dim =
      (bvCols (x :: xs) (root p.kind)).tail.sum + bvExtra (x :: xs) (root p.kind) := by
  rw [source_size]
  have h : OrbitInput (x :: xs) (root p.kind) := (GoodParameter.parameter p).orbit
  refine Eq.trans ?_ (bvCols_dimension_step h)
  cases p.kind <;> rfl

theorem definite_source_size
    (h : (TargetGroup p).sig.p = 0 ∨ (TargetGroup p).sig.q = 0) :
    (SourceGroup p).sig.dim = bvExtra (x :: xs) (root p.kind) := by
  obtain ⟨E,f,e⟩ := painted_diagram p
  have hi : OrbitInput (x :: xs) (root p.kind) := (GoodParameter.parameter p).orbit
  rw [TargetGroup,painted_signature] at h
  rw [source_columns,definite_shape (E := E) (by rw [e];exact h) f (bvCols_spec hi).sorted,
    zero_add]

theorem compact_target_size [CompactSpace (TargetGroup p).G] :
    (SourceGroup p).sig.dim = 0 := by
  have r := (TargetGroup p).compact_iff_rank.mp inferInstance
  have a := (TargetGroup p).sig.valid
  have b := (SourceGroup p).sig.valid
  have e := target_size p
  have f := source_size p
  have hx : 0 < x := (GoodParameter.parameter p).orbit.head_pos
  have h := definite_source_size p
  rw [target_kind] at a
  rw [source_kind] at b
  unfold Signature.rank at r
  rw [target_kind] at r
  cases k : p.kind <;>
    simp only [k,Kind.dual,root,orbitDim,Signature.dim,List.sum_cons,Valid,bvExtra] at r a b e f h ⊢
  case Cstar =>
    have q := h (by omega)
    have hb : (balancedHead (x :: xs)).toNat ≤ 1 := by cases balancedHead (x :: xs) <;> decide
    omega
  all_goals omega

end BMSZ.Howe.SmoothTower
