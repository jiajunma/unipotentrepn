import CombUnipotent.AC.SectionBounds
import CombUnipotent.AC.LaurentSymbols
import CombUnipotent.AC.DegreeShift
import CombUnipotent.AC.ShiftSections

/-! # The Laurent presentation of an exhaustive filtration by natural numbers -/

noncomputable section
namespace BMSZ.AC.Filtered
open Module
open scoped Classical
open Analysis.SectionTen.Moment

variable {V W X Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

namespace Natural

variable (F : Layers V X) (hf : ∀ x, ∃ n, x ∈ F.space n)

/-- Below zero the coefficient must belong to the zero layer. -/
def levels (h : ∀ x, ∃ n, x ∈ F.space n) : Levels ℂ X where
  piece i := F.space i.toNat
  mono _ _ hi := F.mono (Int.toNat_le_toNat hi)
  exhaust x := by
    obtain ⟨n,hn⟩ := h x
    exact ⟨n,by simpa only [Int.toNat_natCast] using hn⟩

variable (j : ℤ)

theorem cutoff (z : ((levels F hf).delay j).rees) (i : ℤ) (hi : i ≤ j) :
    z.val i = 0 := by
  have h : z.val i ∈ F.space (i-j).toNat := z.prop.1 i
  rwa [show (i-j).toNat = 0 by omega,F.start,Submodule.mem_bot] at h

/-- The offset j is allowed to be negative. No finite dimensionality
assumption on the filtered vector space is used. -/
def sections (h : ∀ x, ∃ n, x ∈ F.space n) (j : ℤ) :
    ((levels F h).delay j).rees ≃ₗ[ℂ] F.sections where
  toFun z := ⟨fun n ↦ z.val (n+j),by
    refine ⟨fun n ↦ ?_,restrict_tail j z.val z.prop.2⟩
    have hz : z.val (n+j) ∈ F.space ((n : ℤ)+j-j).toNat := z.prop.1 _
    rwa [add_sub_cancel_right,Int.toNat_natCast] at hz⟩
  invFun z := ⟨fun i ↦ z.val (i-j).toNat,
    ⟨fun i ↦ z.prop.1 _,extend_finite j z.val (F.degree_zero z) z.prop.2⟩⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    change z.val (((i-j).toNat : ℤ)+j) = z.val i
    by_cases hi : j ≤ i
    · exact congrArg z.val (by omega)
    rw [cutoff F h j z _ (by omega),cutoff F h j z i (by omega)]
  right_inv z := by
    apply Subtype.ext
    funext n
    change z.val ((n : ℤ)+j-j).toNat = z.val n
    rw [add_sub_cancel_right,Int.toNat_natCast]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lower_iff (z : ((levels F hf).delay j).rees) :
    z ∈ ((levels F hf).delay j).shift.range ↔ sections F hf j z ∈ F.lower := by
  rw [LinearMap.mem_range,← ((levels F hf).delay j).symbol_eq_zero,Levels.symbol_zero_iff]
  change (∀ i : ℤ, z.val i ∈ F.space (i-1-j).toNat) ↔
    ∀ n : ℕ, z.val (((n+1 : ℕ) : ℤ)+j) ∈ F.space n
  simp only [Nat.cast_add,Nat.cast_one]
  exact lower_indices j z.val (cutoff F hf j z) (fun n x ↦ x ∈ F.space n)
    (fun n ↦ (F.space n).zero_mem)

theorem lower :
    ((levels F hf).delay j).shift.range.map (sections F hf j).toLinearMap = F.lower := by
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact (lower_iff F hf j z).mp hz
  intro y hy
  obtain ⟨z,rfl⟩ := (sections F hf j).surjective y
  exact ⟨z,(lower_iff F hf j z).mpr hy,rfl⟩

def symbols (h : ∀ x, ∃ n, x ∈ F.space n) (j : ℤ) :
    ((levels F h).delay j).Gr ≃ₗ[ℂ] F.Gr :=
  Submodule.Quotient.equiv _ _ (sections F h j) (lower F h j)

theorem apply_symbol (z : ((levels F hf).delay j).rees) :
    symbols F hf j (((levels F hf).delay j).symbol z) =
      F.lower.mkQ (sections F hf j z) := rfl

theorem pure (n : ℕ) (x : F.space n) :
    ∃ z : ((levels F hf).delay j).rees,
      (∀ i, z.val i = if i = (n : ℤ)+j then x.val else 0) ∧
      symbols F hf j (((levels F hf).delay j).symbol z) = F.term n x := by
  let z := (sections F hf j).symm (F.pureSection n x)
  refine ⟨z,fun i ↦ ?_,?_⟩
  · change (if (i-j).toNat = n then x.val else 0) = _
    by_cases hi : j ≤ i
    · simp only [show (i-j).toNat = n ↔ i = (n : ℤ)+j by omega]
    rw [ite_eq_right (by omega : i ≠ (n : ℤ)+j)]
    split
    · have h : x.val ∈ F.space 0 := F.mono (by omega : n ≤ 0) x.prop
      rwa [F.start,Submodule.mem_bot] at h
    rfl
  rw [apply_symbol,show sections F hf j z = _ from (sections F hf j).apply_symm_apply _]
  rfl

end Natural

end BMSZ.AC.Filtered
