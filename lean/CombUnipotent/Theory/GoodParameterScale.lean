import CombUnipotent.Theory.GoodParameterWall

/-! # The range of the dual pairs and the zero oscillator -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

/-- At the pair of two zero spaces the chosen oscillator has a
one-dimensional space. The condition concerns the groups alone. -/
def Zero (M : Models) : Prop :=
  ∀ s, M.pair s (0,0) (0,0) → Nonempty ((M.W s (0,0) (0,0)).V ≃L[ℂ] ℂ)

theorem vacant {T : Tower} {C : Charts T} {S : Stage} {s z}
    (u : Position C S s z) (hd : S.sig.dim = 0) : z = (0,0) := by
  rw [← u.sign]
  change S.sig.p + S.sig.q = 0 at hd
  exact Prod.ext (Nat.add_eq_zero_iff.mp hd).1 (Nat.add_eq_zero_iff.mp hd).2

namespace Catalog
variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (r : M.Registered) (k : Parameter)

omit [LocalAssumptions D] in
theorem zeroSpace (h : Zero M) : (M.tensors r.stable).ZeroSpace (b.charts r) := by
  intro S A s z w u v hp hs ha
  obtain rfl := vacant u hs
  obtain rfl := vacant v ha
  exact h _ hp

/-- Ordinary membership of each pair of valid forms suffices to
define the recursive coordinates. -/
theorem pairs (h : ∀ s z w, Parameter.Valid s z → Parameter.Valid s.dual w → M.pair s z w) :
    Pairs M := by
  intro ys y p
  refine h _ _ _ (parameter p).valid ?_
  rw [← p.dual]
  exact (parameter p.tail).valid

end Catalog

end BMSZ.Theory.GoodParameter
