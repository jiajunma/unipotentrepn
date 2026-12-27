import CombUnipotent.Theory.OrthogonalPiece

/-! # Freeness of the actual determinant twist by saturation -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open FinalTwist

namespace Orthogonal

variable {S : Stage} {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {u : Position C S s z} {a b c : T.A}

/-- Equality in the upper bound forces every constituent chosen this
way to occur in two full representations. -/
theorem free {Y : Type} [Finite Y] {ρ : Y → Action (SpecialGroup S)}
    (hs : Distinct u) (hh : Hits u ρ)
    (hc : Nat.card (C.Unip S.rows s z) = 2 * Nat.card Y)
    (x : C.Unip S.rows s z) : ¬Central.DetFixed u x.val := by
  choose π hp using hh
  have H (x y : C.Unip S.rows s z) (he : π x = π y) : Related u x.val y.val := by
    have hx := hp x
    rw [he] at hx
    exact Piece.related hx.some (hp y).some
  have ht (a b c : C.Unip S.rows s z) (e : π a = π b) (d : π b = π c)
      (ab : a ≠ b) (bc : b ≠ c) : a = c := by
    by_contra ac
    exact no_three (hs a b ab) (hs b c bc) (hs a c ac) b.property.irr (H a b e) (H b c d)
  obtain ⟨w,he,hn⟩ := partner π hc ht x
  exact no_fixed (hs w x hn) (H w x he)

end Orthogonal

end BMSZ.Theory
