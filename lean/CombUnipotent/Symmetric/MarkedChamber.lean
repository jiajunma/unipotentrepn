import CombUnipotent.Symmetric.MarkedImaginary
import CombUnipotent.Specht.PairingColumns
import Mathlib.Order.Preorder.Finite

/-! # The stabilizer of a positive imaginary system has trivial restricted sign -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv OAI.Saxl
open scoped Classical

variable {n : ℕ} (x : Marked n) (o : S n) (g : x.bare.stab)

/-- On a unitary Cartan the chamber fixes the ordered set of single letters pointwise. -/
theorem fixes_singles (h : x.chamber true o g.val) (i : Fin n) (hi : x.partner i = i) :
    g.val i = i := by
  let A := {k : Fin n // x.partner (o.symm k) = o.symm k}
  let f : A → A := fun k ↦ ⟨o (g.val (o.symm k.val)), by
    rw [o.symm_apply_apply, (x.mem_bare _).mp g.prop, k.prop]⟩
  have hm : StrictMono f := by
    intro a b hab
    have hn : o.symm a.val ≠ o.symm b.val := o.symm.injective.ne
      (show a.val < b.val from hab).ne
    have he := (x.chamber_iff true o g).mp h _ _ ((x.unitary_iff _ _).mpr
      ⟨hn, a.prop, b.prop⟩)
    exact he.mpr (by simpa only [apply_symm_apply] using (show a.val < b.val from hab))
  let k : A := ⟨o i, by simpa using hi⟩
  have he := congrArg Subtype.val (hm.apply_eq (x := k))
  change o (g.val (o.symm (o i))) = o i at he
  simpa using he

def firstEnd (i : Fin n) := o i < o (x.partner i)

theorem mate_first (i : Fin n) (hi : x.partner i ≠ i) :
    x.firstEnd o (x.partner i) ↔ ¬x.firstEnd o i := by
  unfold firstEnd
  rw [x.twice i, not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left (o.injective.ne hi))

theorem preserves_first (h : x.chamber false o g.val) (i : Fin n) :
    x.firstEnd o (g.val i) ↔ x.firstEnd o i := by
  unfold firstEnd
  rw [(x.mem_bare _).mp g.prop]
  by_cases hi : x.partner i = i
  · simp [hi]
  exact (x.chamber_iff false o g).mp h _ _ ((x.linear_iff _ _).mpr ⟨Ne.symm hi, rfl⟩)

/-- A permutation preserving the orientation on all pairs restricts to a square.
The extra single letters need no extension of the matching. -/
theorem linear_chamber_sign (h : x.chamber false o g.val) :
    x.bare.imSign false g = 1 := by
  let r := Matching.halfPerm (x.firstEnd o) g.val (x.preserves_first o g h)
  have hr (i) : r i = if x.firstEnd o i then g.val i else i := rfl
  have hc := (x.mem_bare _).mp g.prop
  have he : x.bare.restrict false g = x.partner * r * (x.partner * r) := by
    apply Equiv.ext
    intro i
    change (if x.partner i = i ↔ false = true then g.val i else i) = _
    simp only [Perm.mul_apply, hr]
    by_cases hi : x.partner i = i
    · simp [firstEnd, hi]
    by_cases hp : x.firstEnd o i
    · have hgi : x.partner (g.val i) ≠ g.val i := by rw [hc]; exact g.val.injective.ne hi
      simp [hi, hp, x.mate_first o _ hgi, x.preserves_first o g h, x.twice (g.val i)]
    · simp [hi, hp, x.mate_first o _ hi, hc, x.twice i]
  rw [imSign, MonoidHom.comp_apply, he, map_mul, signC_mul_self]

theorem chamber_sign (u : Bool) (h : x.chamber u o g.val) : x.bare.imSign u g = 1 := by
  cases u
  · exact x.linear_chamber_sign o g h
  have he : x.bare.restrict true g = 1 := by
    apply Equiv.ext
    intro i
    change (if x.partner i = i ↔ true = true then g.val i else i) = i
    by_cases hi : x.partner i = i
    · simp [hi, x.fixes_singles o g h i hi]
    · simp [hi]
  rw [imSign, MonoidHom.comp_apply, he, map_one]

end BMSZ.Counting.Symmetric.Marked
