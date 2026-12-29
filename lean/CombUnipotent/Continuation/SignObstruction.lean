import CombUnipotent.Continuation.SpecialWall

/-!
# Detecting the wrong special label

The sign twist need not preserve the special member of a family.
A nonzero character on an odd element suffices to distinguish the
two labels, even when they have the same dimension. All statements
are uniform in the finite group and use no exceptional character data.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.IntegralCells
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl JInduction
open scoped Classical TensorProduct

variable {G H L Ω : Type} [Group G] [Group H] [Finite G]
  [Fintype L] [PartialOrder Ω] {S : Resolution G L} {φ : H →* G}
  (P : IntegralCells S φ Ω)

theorem twist_trace (x : L) (g : G) :
    (S.action (P.j x)).character g = P.χ g * (S.action x).character g := by
  rw [char_iso (P.act x),char_twist]

theorem twist_dimension (x : L) :
    (S.action (P.j x)).character 1 = (S.action x).character 1 := by
  rw [P.twist_trace,map_one,one_mul]

theorem twist_moved {x : L} {g : G} (hg : P.χ g ≠ 1)
    (hx : (S.action x).character g ≠ 0) : P.j x ≠ x := by
  intro he
  have ht := P.twist_trace x g
  rw [he] at ht
  exact hg (mul_right_cancel₀ hx (ht.symm.trans (one_mul _).symm))

/-- Use a class with nonzero trace to distinguish two labels. Any
additional trace on the sign kernel is unchanged. The last condition
is a separation test on the character table restricted to two columns. -/
theorem twist_at {x y : L} {g z : G}
    (hg : P.χ g ≠ 1) (hx : (S.action x).character g ≠ 0)
    (hz : P.χ z = 1)
    (separates : ∀ k, (S.action k).character 1 = (S.action x).character 1 →
      (S.action k).character z = (S.action x).character z → k = x ∨ k = y) :
    P.j x = y :=
  (separates _ (P.twist_dimension x) (by rw [P.twist_trace,hz,one_mul])).resolve_left
    (P.twist_moved hg hx)

variable {P} {R : SpecialLabels P} {i : L}
  {D : P.HighestWall} {Z : Type} [PartialOrder Z] (I : D.Primitive Z)

namespace HighestWall.Primitive

/-- A genuinely different special label in the same family defeats
the printed equivalence. The retained multiplicity at i is still one. -/
theorem obstruction [Finite H] (h : R.Leading i)
    {s : L} (same : P.cell s = P.cell i) (hs : P.a (P.cell s) = R.b s) (hne : i ≠ s) :
    weight S φ i = 1 ∧ R.sp (I.attach I.top) = s ∧
      ∃ u, I.ann u = I.top ∧ R.sp (I.attach (I.ann u)) ≠ i := by
  have he : R.sp (I.attach I.top) = s := by
    rw [I.special_label h,← same]
    exact (R.criterion _).mpr hs
  exact ⟨h.one,he,I.failure h (mt (I.printed_iff h).mpr (by rw [he]; exact Ne.symm hne))⟩

/-- If the prescribed class is nonempty and the twisted label is
nonspecial, the forward implication of the printed Proposition 5.5
fails on an actual surviving basal element. -/
theorem basal_failure [Finite H] (h : R.Leading i)
    (hn : P.a (P.cell i) ≠ R.b i) {B : Type} (M E : B → Prop) (s : B → L)
    (hit : ∃ b, M b) (live : ∀ b, M b → E b)
    (comparison : ∀ b, E b → ∃ u, s b = R.sp (I.attach (I.ann u)) ∧
      (M b ↔ I.ann u = I.top)) :
    ∃ b, M b ∧ E b ∧ s b ≠ i := by
  obtain ⟨b,hb⟩ := hit
  have he := ((I.basal_iff h _ _ _ (live b) (comparison b)).mp hb).1
  refine ⟨b,hb,live b hb,fun hi ↦ hn ?_⟩
  exact (R.criterion _).mp (he.symm.trans hi)

end HighestWall.Primitive
end BMSZ.Counting.Continuation.IntegralCells
