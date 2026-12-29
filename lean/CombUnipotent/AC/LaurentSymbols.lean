import CombUnipotent.AC.LaurentLevels

/-! # The coefficient test for reduction modulo the shift -/

noncomputable section
namespace BMSZ.AC.Filtered
open Module
open scoped Classical

variable {k X Y Z : Type} [CommRing k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {F : Levels k X} {G : Levels k Y} {J : Levels k Z}

namespace Levels

variable (F : Levels k X)

/-- The degree n class is the coefficient modulo the previous level,
including at the bottom of a filtration that starts in degree zero. -/
theorem symbol_zero_iff (x : F.rees) :
    F.symbol x = 0 ↔ ∀ n, x.val n ∈ F.piece (n-1) := by
  rw [symbol_eq_zero]
  constructor
  · rintro ⟨y,rfl⟩ n
    exact y.prop.1 (n-1)
  intro h
  have hy : (fun n : ℤ ↦ x.val (n+1)) ∈ F.rees := by
    refine ⟨fun n ↦ ?_,(x.prop.2.image (fun i ↦ i-1)).subset ?_⟩
    · simpa only [add_sub_cancel_right] using h (n+1)
    exact fun n hn ↦ ⟨n+1,hn,add_sub_cancel_right _ _⟩
  refine ⟨⟨_,hy⟩,Subtype.ext ?_⟩
  funext n
  change x.val (n-1+1) = x.val n
  rw [sub_add_cancel]

theorem symbol_eq_iff (x y : F.rees) :
    F.symbol x = F.symbol y ↔ ∀ n, x.val n - y.val n ∈ F.piece (n-1) := by
  rw [← sub_eq_zero,← map_sub,symbol_zero_iff]
  rfl

end Levels

end BMSZ.AC.Filtered
