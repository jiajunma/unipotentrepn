import CombUnipotent.Theory.BadGroupOrbit

/-! # Recover the entire upper bound of Counting Proposition 9.3 from the connected packet -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace Langlands.BadGroup
variable {xs : DualPart} {s : Kind} (h : DualOrbit xs (root s))

theorem base (s : Kind) : Counting.factor [] (kind s) *
    recursiveSpecial [] (kind s) (0, if s = .B then 1 else 0) = 1 := by
  cases s <;> decide

theorem paintings :
    Counting.count (rows xs s) (kind s) (sign xs s) .I =
      Nat.card (Bad.Paint (badDiagram h) s) := by
  dsimp only [Counting.count]
  rw [ite_eq_left (relevant h),(blocks h).1,reduced_sign h,(blocks h).2,base,mul_one]
  dsimp only [badDiagram,Counting.bad]
  rw [glProduct_eq h.gl_sorted (fun k hk ↦ (h.gl k hk).1),
    Nat.card_congr (Bad.glEquiv (Bad.uniform h.gl_sorted (Bad.valid_gl h))),
    Bad.card_GL h.gl_sorted (Bad.valid_gl h)]
  simp only [Bad.glCount,Bad.free,quat]
  rfl

variable {D : LocalData} [LocalAssumptions D] {U : Type} {j : Branch}

theorem upper (hc : Connected D U (rows xs s) (kind s) (sign xs s) j) :
    Nat.card U ≤ Nat.card (Bad.Paint (badDiagram h) s) := by
  rw [hc.count,← paintings h]
  dsimp only [Counting.count]
  rw [ite_eq_left (relevant h)]
  split <;> simp

end Langlands.BadGroup

end BMSZ.Theory
