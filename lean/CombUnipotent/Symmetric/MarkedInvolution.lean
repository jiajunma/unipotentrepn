import CombUnipotent.Symmetric.Coefficients

/-!
# Marked involutions for the type A Cartan calculation

A pair of letters records a complex factor. Each single letter has a component
character for real GL, or a sign of the Hermitian form for a unitary group.
The permutation on the letters supporting the imaginary roots gives a quadratic
character of the stabilizer. It uses the paired letters for the linear groups and
the single letters for the unitary groups.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv OAI.Saxl
open scoped Classical

/-- The two possible markings occur only on single letters. A two-cycle is unmarked. -/
@[ext] structure Marked (n : ℕ) where
  partner : S n
  twice : Function.Involutive partner
  plus : Fin n → Bool
  single : ∀ i, plus i = true → partner i = i

namespace Marked
variable {n : ℕ} (x y : Marked n)

def move (g : S n) (x : Marked n) : Marked n where
  partner := g * x.partner * g⁻¹
  twice i := by simp [x.twice _]
  plus i := x.plus (g⁻¹ i)
  single i hi := by
    change g (x.partner (g⁻¹ i)) = _
    rw [x.single _ hi]
    exact g.apply_symm_apply i

instance action (n : ℕ) : MulAction (S n) (Marked n) where
  smul := move
  one_smul x := by
    change move 1 x = x
    exact Marked.ext (by simp [move]) rfl
  mul_smul g h x := by
    change move (g * h) x = move g (move h x)
    exact Marked.ext (by simp [move, mul_assoc]) rfl

theorem move_iff (g : S n) :
    g • x = y ↔ (∀ i, y.partner (g i) = g (x.partner i)) ∧
      ∀ i, y.plus (g i) = x.plus i := by
  constructor
  · rintro rfl
    change (∀ i, (move g x).partner (g i) = _) ∧ ∀ i, (move g x).plus (g i) = _
    simp [move]
  · rintro ⟨hp, hc⟩
    apply Marked.ext
    · apply Equiv.ext
      intro i
      obtain ⟨j, rfl⟩ := g.surjective i
      change (move g x).partner (g j) = _
      simp [move, hp]
    · funext i
      obtain ⟨j, rfl⟩ := g.surjective i
      change (move g x).plus (g j) = _
      simp [move, hc]

abbrev stab := MulAction.stabilizer (S n) x

theorem mem_stab (g : S n) :
    g ∈ x.stab ↔ (∀ i, x.partner (g i) = g (x.partner i)) ∧
      ∀ i, x.plus (g i) = x.plus i :=
  MulAction.mem_stabilizer_iff.trans (x.move_iff x g)

theorem fixed_iff {g : S n} (h : g • x = y) (i : Fin n) :
    y.partner (g i) = g i ↔ x.partner i = i := by
  rw [((x.move_iff y g).mp h).1, g.injective.eq_iff]

/-- Restrict a stabilizer permutation to the paired or single letters, extending by
the identity on the other letters. -/
def part (u : Bool) (g : x.stab) (i : Fin n) :=
  if x.partner i = i ↔ u = true then g.val i else i

theorem part_one (u : Bool) (i : Fin n) : x.part u 1 i = i := by simp [part]

theorem part_mul (u : Bool) (g h : x.stab) (i : Fin n) :
    x.part u (g * h) i = x.part u g (x.part u h i) := by
  have he := x.fixed_iff x (g := h.val) (MulAction.mem_stabilizer_iff.mp h.prop) i
  by_cases hi : x.partner i = i ↔ u = true
  · simp only [part, hi, ite_true, he]
    rfl
  · simp [part, hi]

def restrict (u : Bool) : x.stab →* S n where
  toFun g :=
    { toFun := x.part u g
      invFun := x.part u g⁻¹
      left_inv i := by rw [← part_mul, inv_mul_cancel, part_one]
      right_inv i := by rw [← part_mul, mul_inv_cancel, part_one] }
  map_one' := Equiv.ext (x.part_one u)
  map_mul' g h := Equiv.ext (x.part_mul u g h)

def imSign (u : Bool) : x.stab →* ℂ := signC.comp (x.restrict u)

theorem imSign_sq (u : Bool) (g : x.stab) : x.imSign u g * x.imSign u g = 1 :=
  signC_mul_self _

end Marked
end BMSZ.Counting.Symmetric
