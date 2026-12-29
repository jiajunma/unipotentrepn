import CombUnipotent.Analysis.NativeRallisBlockComplex

/-! # The general splitting of Section 7.2 and comparison with lift coordinates -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}

namespace BlockRow

theorem coordinates_of_family {F : Family A U R s xs q}
    {i : Cases s xs} (u : F.Coordinates i) :
    ∃ v : (F.toBlockRow i).Coordinates,
      v.first = u.first ∧ v.second = u.second ∧ HEq v.split u.split := by
  have h := congrArg Prod.fst F.final
  simp only [finalSig,eqPair,Prod.fst_add,← F.source] at h
  have e : kappa s xs.sum (q.1+q.2) = U.sig.p - A.sig.p := by
    rw [← F.source,h,Nat.add_sub_cancel_left]
  have hv := u.size
  rw [e] at hv
  have he (r t) (a : r = t) (x : NativeDecomposition A U r) :
      ∃ y : NativeDecomposition A U t, HEq y x := by
    subst t
    exact ⟨x,HEq.rfl⟩
  obtain ⟨y,hy⟩ := he _ _ e u.split
  exact ⟨⟨u.first,u.second,y,hv⟩,rfl,rfl,hy⟩

/-- The split space and the two coordinate inequalities suffice.
The two actual block maps, the orthogonal sum and the compact
middle homomorphism are retained. -/
theorem doubling_chart (b : Block.System A U R) (hr : SiegelSeed.Split R.space)
    (hp : A.sig.p ≤ U.sig.p) (hq : A.sig.q ≤ U.sig.q) :
    ∃ (F : BlockRow A U R A.sig.kind.dual) (u : F.Coordinates),
      F.j = b.j ∧ F.ι = b.ι ∧ F.d.space = b.space ∧
      U.sig.dim = A.sig.dim + 2 * (U.sig.p - A.sig.p) ∧
      Continuous u.frame.embedding ∧ Function.Injective u.frame.embedding ∧
      IsClosed (u.frame.native.large : Set R.G) ∧
      IsClosed (u.frame.native.W.small : Set U.G) := by
  have h := Block.flagRank_of b hr hp hq
  obtain ⟨F,hj,hi,hd⟩ := exists_row b h.kind
  let u := F.coordinates h
  exact ⟨F,u,hj,hi,hd,h.target,u.frame.continuous,u.frame.injective,
    u.frame.native.closed_large,u.frame.native.closed⟩

end BlockRow

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
