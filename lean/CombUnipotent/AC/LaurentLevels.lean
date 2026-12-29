import CombUnipotent.AC.ReesMembership
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Int.Interval

/-! # Finite Laurent sums formed from an exhaustive filtration -/

noncomputable section
namespace BMSZ.AC.Filtered
open Module
open scoped Classical

/-- The indices may be negative, and no separation at the lower end
or finite generation of any piece is required. -/
structure Levels (k X : Type) [CommRing k] [AddCommGroup X] [Module k X] where
  piece : ℤ → Submodule k X
  mono : Monotone piece
  exhaust : ∀ x, ∃ n, x ∈ piece n

variable {k X Y Z : Type} [CommRing k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]

namespace Levels

variable (F : Levels k X)

/-- The Rees term as actual finite Laurent sums with bounded coefficients. -/
def rees : Submodule k (ℤ → X) where
  carrier := {x | (∀ i, x i ∈ F.piece i) ∧ (Function.support x).Finite}
  zero_mem' := ⟨fun i ↦ (F.piece i).zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,sx⟩ ⟨hy,sy⟩
    exact ⟨fun i ↦ (F.piece i).add_mem (hx i) (hy i),
      (sx.union sy).subset (Function.support_add _ _)⟩
  smul_mem' := by
    rintro c x ⟨hx,sx⟩
    refine ⟨fun i ↦ (F.piece i).smul_mem c (hx i),sx.subset ?_⟩
    exact fun i hi h ↦ hi (by simp [Pi.smul_apply,h])

def shift : End k F.rees where
  toFun x := ⟨fun i ↦ x.val (i-1),by
    refine ⟨fun i ↦ F.mono (show i-1 ≤ i by omega) (x.prop.1 _),
      (x.prop.2.image (fun i ↦ i+1)).subset ?_⟩
    exact fun i hi ↦ ⟨i-1,hi,sub_add_cancel _ _⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_injective : Function.Injective F.shift := by
  intro x y h
  apply Subtype.ext
  funext i
  have he := congrArg (fun z : F.rees ↦ z.val (i+1)) h
  change x.val (i+1-1) = y.val (i+1-1) at he
  simpa only [add_sub_cancel_right] using he

theorem shift_pow (n : ℕ) (x : F.rees) (i : ℤ) :
    ((F.shift ^ n) x).val i = x.val (i - n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change ((F.shift ^ n) x).val (i-1) = _
    rw [ih]
    exact congrArg x.val (show i - 1 - (n : ℤ) = i - (n+1 : ℕ) by omega)

theorem shift_pow_injective (n : ℕ) : Function.Injective (F.shift ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ _ h ↦ h
  | succ n ih =>
    rw [pow_succ']
    exact F.shift_injective.comp ih

/-- Associated graded, reducing finite Laurent sums modulo the shift. -/
abbrev Gr := F.rees ⧸ F.shift.range

def symbol : F.rees →ₗ[k] F.Gr := F.shift.range.mkQ

theorem symbol_onto : Function.Surjective F.symbol := F.shift.range.mkQ_surjective

theorem symbol_eq_zero (x : F.rees) :
    F.symbol x = 0 ↔ ∃ y, F.shift y = x := by
  rw [← LinearMap.mem_ker, symbol, Submodule.ker_mkQ]
  rfl

theorem symbol_shift (x : F.rees) : F.symbol (F.shift x) = 0 :=
  (F.symbol_eq_zero _).2 ⟨x,rfl⟩

end Levels

/-- A filtration preserving linear map. -/
structure Arrow (F : Levels k X) (G : Levels k Y) where
  base : X →ₗ[k] Y
  maps : ∀ i, ∀ x ∈ F.piece i, base x ∈ G.piece i

end BMSZ.AC.Filtered
