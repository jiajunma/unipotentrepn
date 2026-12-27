import CombUnipotent.Theory.GoodSingletonLine

/-! # The admissible zero pairs have trivial groups -/

noncomputable section

namespace BMSZ.Theory.GoodSingleton
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds GoodParameter
open Analysis.Heisenberg Analysis.SectionTen

variable {T : Tower} {C : Charts T} {S A : Stage} {s : Kind} {z w : Signs}

theorem even_zero (u : Position C S s z) (hs : S.sig.dim = 0) : s ≠ .B := by
  intro h
  have e := S.dimension
  rw [hs,u.kind,h,show Kind.B.shift = 1 from rfl,Nat.cast_zero] at e
  have hp : 0 < (S.rows.sum : ℝ) + 1 := by positivity
  exact hp.ne e

theorem linear_pair (u : Position C S s z) (v : Position C A s.dual w)
    (hs : S.sig.dim = 0) (ha : A.sig.dim = 0) : S.sig.kind ≠ .M ∧ A.sig.kind ≠ .M := by
  have h := even_zero u hs
  have f := even_zero v ha
  rw [u.kind,v.kind]
  cases s <;> simp_all [Kind.dual]

theorem group_zero (u : Position C S s z) (hs : S.sig.dim = 0)
    (e : S.sig.kind ≠ .M) (h : S.linear) : Subsingleton (T.G s z) := by
  have := Stage.trivial hs (h e)
  exact u.group.symm.injective.subsingleton

variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (r : M.Registered D)

theorem linear (u : Position (b.charts r) S s z) : S.linear := by
  apply b.every r _ u
  intro i _
  exact (b.realForm i).cover.linear

theorem zeroSpace (a : b.Categories) (n : Nonzero M) :
    (M.tensors r.stable).ZeroSpace (b.charts r) := by
  intro S A s z w u v h hs ha
  obtain rfl := vacant u hs
  obtain rfl := vacant v ha
  obtain ⟨e,f⟩ := linear_pair u v hs ha
  let P := M.dualPair s (0,0) (0,0)
  have : Subsingleton P.target.G := group_zero u hs e (linear b r u)
  have : Subsingleton P.source.G := group_zero v ha f (linear b r v)
  obtain ⟨hn,hp⟩ := n s h
  have : Nontrivial P.W.V := hn
  have : PolynormableSpace ℂ P.W.V := hp
  have : SeparatingDual ℂ P.W.V := Moment.separating
  have c := Catalog.category r a
  exact oscillatorLine (P := P) (r.howe h)
    (c.lines v (UnitaryCharacter.trivial _)) (c.lines u (UnitaryCharacter.trivial _))

end BMSZ.Theory.GoodSingleton
