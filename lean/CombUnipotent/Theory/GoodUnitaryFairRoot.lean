import CombUnipotent.Theory.GoodUnitaryFairCover
import CombUnipotent.Theory.GoodUnitaryFairCentral
import CombUnipotent.Theory.GoodUnitaryFairTop
import CombUnipotent.Theory.GoodUnitaryFairParameter

/-! # Existence and uniqueness of the square-root character -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

namespace Blocks
variable {pq : Signs} (B : Blocks pq) {cv : Bool}

def SquareRoot (cv : Bool) (l : B.Index → ℤ) : Prop :=
  ∀ x : B.lifted cv, B.inducing cv l x ^ 2 = (B.dualAction (B.ordinary cv x)).det

theorem square_formula (l : B.Index → ℤ) (x : B.lifted cv) :
    B.inducing cv l x ^ 2 =
      (B.character (fun i ↦ 2 * l i + cv.toNat) (B.ordinary cv x) : ℂ) := by
  have hw : (fun i ↦ 2 * l i + (cv.toNat : ℤ)) =
      (fun i ↦ (1 : ℤ) * cv.toNat) + (fun i ↦ l i * (2 : ℤ)) := by
    ext i
    rw [Pi.add_apply]
    ring
  rw [B.inducing_apply,mul_pow,B.phase_square,hw,B.character_add,B.character_power,
    B.character_power,zpow_natCast,show (2 : ℤ) = (↑(2 : ℕ) : ℤ) from rfl,zpow_natCast,
    Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
  rfl

theorem root_iff (l : B.Index → ℤ) :
    B.SquareRoot cv l ↔ ∀ i, 2 * l i + cv.toNat = B.exponent i := by
  constructor
  · intro h
    refine congrFun (B.faithful (l := fun i ↦ 2 * l i + cv.toNat) (m := B.exponent) ?_)
    intro y
    obtain ⟨x,rfl⟩ := B.ordinary_onto cv y
    apply Units.ext
    rw [← B.square_formula,← B.top_det,h]
  · intro h x
    rw [B.square_formula,B.top_det,funext h]

theorem unique_root {l : B.Index → ℤ} (h : B.SquareRoot cv l) :
    TypeA.Good cv B.lengths ∧ l = B.weight cv := by
  have hl := (B.root_iff l).mp h
  have hg := (B.integral_iff cv).mp ⟨l,hl⟩
  exact ⟨hg,funext fun i ↦ by
    have hi := hl i
    have hw := B.double_weight hg i
    omega⟩

theorem exists_root (cv : Bool) :
    (∃ l, B.SquareRoot cv l) ↔ TypeA.Good cv B.lengths := by
  simp only [B.root_iff,B.integral_iff]

theorem canonical {cv : Bool} (h : TypeA.Good cv B.lengths) :
    B.SquareRoot cv (B.weight cv) := (B.root_iff _).mpr (B.double_weight h)

theorem fair_of_root {l : B.Index → ℤ} (h : B.SquareRoot cv l) : B.WeaklyFair l := by
  obtain ⟨hg,rfl⟩ := B.unique_root h
  exact B.weaklyFair hg

end Blocks

theorem pup_root (t : PUP) :
    (ofPUP t).SquareRoot t.cover ((ofPUP t).weight t.cover) :=
  (ofPUP t).canonical (pup_good t)

end BMSZ.Theory.GoodUnitary.Fair
