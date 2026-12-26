import CombUnipotent.Continuation.Charts

/-! # The geometric cutoff and the finite test at each simple representation -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
variable {xs : DualPart} {s : Kind} {i : Branch} {p q : Pair}
variable [Finite G] [Finite H] {L : Type} [Fintype L]
  {S : Resolution G L} {A : L → Prop} {φ : H →* G}
  {h : DualOrbit xs (root s)}

def standard (S : Resolution G L) (φ : H →* G) (l : L) : Test where
  K := H
  W := G
  φ := φ
  rep := S.rep l

/-- The labeling of an arbitrary resolution in the neutral coordinates.
The last two comparisons concern the restricted representations, before
taking any multiplicities. The equality identifying the associated-variety
cut with the symbol cut is stated separately. -/
structure Catalogue (S : Resolution G L) (φ : H →* G)
    (h : DualOrbit xs (root s)) (i : Branch) where
  code : L → Symbols.Labels
  inj : Function.Injective code
  fromLabel (l : L) : ∃ p q a b,
    Ranked (Bpart xs s) p ∧ Ranked (Gpart xs s) q ∧ code l = name xs s p q a b
  toLabel (p q : Pair) (a b : Branch) :
    Ranked (Bpart xs s) p → Ranked (Gpart xs s) q → ∃ l, code l = name xs s p q a b
  embeds (l : L) (p q : Pair) (a b : Branch)
    (hp : Ranked (Bpart xs s) p) (hq : Ranked (Gpart xs s) q) :
    code l = name xs s p q a b →
    (standard S φ l).Embeds ((whole _ p hp).prod (whole _ q hq))
  trace (l : L) (p q : Pair) (a b : Branch) (X Y : Test) :
    code l = name xs s p q a b → Charts h i p q a b X Y →
    (standard S φ l).SameTrace (X.prod Y)

namespace Catalogue
variable (T : Catalogue S φ h i)

/-- The orbit and symbol rules need agree only on constituents of
the stabilizer induction, as in (3.23). -/
def Cutoff (A : L → Prop) : Prop :=
  ∀ l p q a b, T.code l = name xs s p q a b → weight S φ l ≠ 0 → (A l ↔ Match xs s p q)

theorem weight_le (l : L) (a b : Branch)
    (hp : Ranked (Bpart xs s) p) (hq : Ranked (Gpart xs s) q)
    (he : T.code l = name xs s p q a b) (hm : Match xs s p q) :
    weight S φ l ≤ Symbols.joint (Bpart xs s) (Gpart xs s) p q := by
  have hu := (T.embeds l p q a b hp hq he).le
  rw [Test.mult_prod,whole_mult,whole_mult] at hu
  rw [joint_prod,Component.truncated,Component.truncated,ite_eq_left hm.1,ite_eq_left hm.2]
  exact hu

theorem weight_eq (l : L) (a b : Branch) (he : T.code l = name xs s p q a b)
    (hj : Symbols.joint (Bpart xs s) (Gpart xs s) p q = 1) :
    weight S φ l = if T.code l = encode xs s i (p,q) then 1 else 0 := by
  obtain ⟨X,Y,hf,hv⟩ := obtain_charts h i a b hj
  rw [he]
  exact (T.trace l p q a b X Y he hf).eq.trans hv

end Catalogue

end BMSZ.Counting.Continuation
