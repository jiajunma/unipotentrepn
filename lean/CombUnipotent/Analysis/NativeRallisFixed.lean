import CombUnipotent.Analysis.NativeRallisPositiveBlocks

/-! # Prescribed blocks of arbitrary residual rank -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}

/-- The indexing partition describes an auxiliary split on the same large group.
The actual source and target are constrained solely by the given signatures
and block embeddings. In particular their dimensions may be equal. -/
structure Fixed (s : Kind) (xs : DualPart) (q : Signs) (A U R : ClassicalGroup) where
  block : Block.System A U R
  aux : Setup s xs (small s)
  source : (A.sig.p,A.sig.q) = q
  final : (U.sig.p,U.sig.q) = finalSig s xs q
  src : A.sig.kind = s.dual
  tgt : U.sig.kind = s.dual
  rank : A.sig.dim + kappa s xs.sum (q.1 + q.2) = splitRank s xs.sum

variable {t : Signature} {κ : ℕ}

/-- The residual rank can be zero. No descent hypothesis is imposed on the source. -/
theorem fixed_blocks (b : Block.System A U R) (h : Split t A.sig U.sig κ) :
    ∃ (xs : DualPart) (Z : Fixed t.kind xs (A.sig.p,A.sig.q) A U R),
      xs.sum = t.dim ∧ Z.block = b ∧ kappa t.kind xs.sum A.sig.dim = κ := by
  have a : Allowed t.kind t.dim := ⟨h.size,dim_parity t⟩
  have he : kappa t.kind (columns t.kind t.dim).sum A.sig.dim = κ := by
    rw [sum_columns a]; exact rank_eq h
  have hr : A.sig.dim + κ = splitRank t.kind t.dim := by
    rw [h.ambient]
    cases e : t.kind <;> simp [half,e,splitRank]
  refine ⟨_,⟨b,setup a,rfl,?_,h.src,h.tgt,?_⟩,sum_columns a,rfl,he⟩
  · simp only [finalSig,eqPair]
    exact Prod.ext (h.left.trans (congrArg (A.sig.p+·) he.symm))
      (h.right.trans (congrArg (A.sig.q+·) he.symm))
  change A.sig.dim + kappa _ _ A.sig.dim = _
  rw [he,sum_columns a]
  exact hr

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
