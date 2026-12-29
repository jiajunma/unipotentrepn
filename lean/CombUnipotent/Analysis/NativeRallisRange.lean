import CombUnipotent.Analysis.NativeRadial
import CombUnipotent.Analysis.NativeSplit
import CombUnipotent.Analysis.IntegralTenTotal

/-!
# The full parameter range in JAMS (7.19) and (7.20)

The scalar decomposition requires no orbit as input. To use the common family
of diagrams, construct a split for every allowed size. The metaplectic row
needs an odd orthogonal summand. Use a line in that case, and zero otherwise.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult RootDensity
open ActualMargins (Split half)
open Symplectic Symplectic.Two
open scoped Classical

structure Allowed (s : Kind) (k : ℕ) : Prop where
  size : 2 ≤ k
  parity : k % 2 = if s = .B then 1 else 0

def splitRank (s : Kind) (k : ℕ) : ℕ :=
  match s with
  | .B | .D => k - 1
  | .C | .M => k + 1
  | .Cstar | .Dstar => k

structure Large (s : Kind) (k : ℕ) (r : Signature) : Prop where
  kind : r.kind = (Positive.source s).dual
  left : r.p = splitRank s k
  right : r.q = splitRank s k

def columns (s : Kind) (k : ℕ) : DualPart :=
  if s = .M then [k-1,1] else [k]

def small (s : Kind) : Signs := if s = .M then (1,0) else (0,0)

variable {s : Kind} {k : ℕ} (a : Allowed s k)

include a in
/-- The second coordinate is the determinant index. It occurs twice exactly
in part (b). The signs in part (d) are complex dimensions. -/
theorem tests_iff (x y : ℕ) (b : Bool) :
    ((x,y),b) ∈ tests s k ↔ Valid s x y ∧ x+y = k ∧ (b = true → s = .C ∨ s = .M) := by
  have he := a.parity
  cases s <;> cases b <;>
    simp [tests,oddFree,Valid,eqPair,quaternionic,bothEven] at he ⊢ <;> omega

include a in
theorem exists_test : (tests s k).Nonempty := by
  have he := a.parity
  by_cases h : oddFree s
  · refine ⟨((k,0),false),(tests_iff a _ _ _).mpr ⟨?_,by omega,by simp⟩⟩
    cases s <;> simp [Valid,oddFree] at h he ⊢ <;> omega
  refine ⟨((k/2,k/2),false),(tests_iff a _ _ _).mpr ⟨?_,?_,by simp⟩⟩ <;>
    cases s <;> simp [Valid,oddFree] at h he ⊢ <;> omega

include a in
theorem sum_columns : (columns s k).sum = k := by
  have := a.size
  unfold columns
  split <;> simp
  omega

include a in
theorem setup : Setup s (columns s k) (small s) := by
  have he := a.parity
  have hk := a.size
  refine ⟨?_,⟨?_,?_⟩,by rw [sum_columns a]; exact hk,by rw [sum_columns a]; exact he,?_⟩ <;>
    cases s <;>
    simp [columns,small,Good,DualPart.RegularDescent,orthogonal,quaternionic,first,second,
      Kind.dual,Valid,Parity,DualPart.PairParity,List.sortedGE_iff_pairwise] at he ⊢ <;> omega

variable {xs : DualPart} {q : Signs} (h : Setup s xs q)

theorem allowed : Setup s xs q → Allowed s xs.sum := fun h ↦ ⟨h.size,h.parity⟩

include h in
theorem row (i : Cases s xs) :
    Valid s i.val.1.1 i.val.1.2 ∧ i.val.1.1 + i.val.1.2 = xs.sum :=
  let e := (tests_iff (allowed h) _ _ _).mp i.property
  ⟨e.1,e.2.1⟩

def sig (h : Setup s xs q) (i : Cases s xs) : Signature :=
  ⟨s,i.val.1.1,i.val.1.2,(row h i).1⟩

def start (h : Setup s xs q) : Signature := ⟨s.dual,q.1,q.2,h.src⟩

def finish (h : Setup s xs q) : Signature :=
  let i : Cases s xs := Classical.choice (Finset.nonempty_coe_sort.mpr (exists_test (allowed h)))
  ⟨s.dual,(finalSig s xs q).1,(finalSig s xs q).2,
    h.last_valid (p := i.val.1) (row h i).2 (valid_iff.mp (row h i).1).1⟩

theorem split (i : Cases s xs) :
    Split (sig h i) (start h) (finish h) (kappa s xs.sum (q.1+q.2)) :=
  h.split (p := i.val.1) (row h i).2 (valid_iff.mp (row h i).1).1

theorem ambient {r : Signature} (e : Large s xs.sum r) :
    ActualExtension.Ambient (start h) (finish h) r := by
  let i : Cases s xs := Classical.choice (Finset.nonempty_coe_sort.mpr (exists_test (allowed h)))
  have f := split h i
  have hu := f.ambient
  have ha : half (sig h i) = splitRank s xs.sum := by
    have hi := (row h i).2
    cases s <;> simp [half,sig,Signature.dim,splitRank,hi]
  rw [ha,Signature.dim] at hu
  refine ⟨?_,?_,?_⟩
  · rw [e.left,f.left]
    omega
  · rw [e.right,f.right]
    omega
  · simp only [ActualExtension.orth,e.kind,start,finish]
    cases s <;> simp [Positive.source,Kind.dual]

/-- The prescribed large classical group is unchanged. In particular the two
outer groups are embedded in this group for every row and determinant index. -/
theorem blocks {R : ClassicalGroup} (r : R.CoverData) (e : Large s xs.sum R.sig) :
    Nonempty (Block.System (standardGroup (start h)) (standardGroup (finish h)) R) := by
  refine Block.System.nonempty (standardGroup_cover _) (standardGroup_cover _) r ?_
  rw [standardGroup_sig,standardGroup_sig]
  exact ambient h e

include a in
theorem all_sizes {R : ClassicalGroup} (r : R.CoverData) (e : Large s k R.sig) :
    ∃ (xs : DualPart) (q : Signs) (h : Setup s xs q), xs.sum = k ∧
      Nonempty (Block.System (standardGroup (start h)) (standardGroup (finish h)) R) := by
  refine ⟨_,_,setup a,sum_columns a,blocks _ r ?_⟩
  rwa [sum_columns a]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
