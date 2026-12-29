import CombUnipotent.AC.LaurentSections

/-! # The symbol of a degree-one map with arbitrary exterior offset -/

noncomputable section
namespace BMSZ.AC.Filtered
open Module
open scoped Classical
open Analysis.SectionTen.Moment

variable {V W X Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

namespace Natural

variable {F : Layers V X} {G : Layers W Y} {d : X →ₗ[ℂ] Y}
  (hf : ∀ x, ∃ n, x ∈ F.space n) (hg : ∀ y, ∃ n, y ∈ G.space n)
  (hd : Symbols.Shift F G 1 d)

def raising (f : ∀ x, ∃ n, x ∈ F.space n) (g : ∀ y, ∃ n, y ∈ G.space n)
    (h : Symbols.Shift F G 1 d) : Raising (levels F f) (levels G g) where
  op := d
  raises i x hx := by
    change x ∈ F.space i.toNat at hx
    change d x ∈ G.space (i+1).toNat
    by_cases hi : 0 ≤ i
    · rw [show (i+1).toNat = 1+i.toNat by omega]
      exact h _ x hx
    rw [show i.toNat = 0 by omega,F.start,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _

theorem lifted (j : ℤ) (x : ((levels F hf).delay (j+1)).rees) :
    sections G hg j (((raising hf hg hd).delayed j).lift x) =
      hd.sections (sections F hf (j+1) x) := by
  apply Subtype.ext
  funext n
  change d (x.val ((n : ℤ)+j)) = d (x.val (((n-1 : ℕ) : ℤ)+(j+1)))
  by_cases hn : n = 0
  · rw [cutoff F hf (j+1) x _ (by omega),cutoff F hf (j+1) x _ (by omega)]
  exact congrArg (fun i ↦ d (x.val i)) (by omega)

/-- Compatibility on every class, including the boundary term at index zero. -/
theorem shift_symbol (j : ℤ) (x : ((levels F hf).delay (j+1)).Gr) :
    symbols G hg j (((raising hf hg hd).delayed j).gr x) =
      hd.graded (symbols F hf (j+1) x) := by
  obtain ⟨z,rfl⟩ := ((levels F hf).delay (j+1)).symbol_onto x
  rw [Arrow.gr_symbol,apply_symbol,apply_symbol,hd.mk,lifted]

theorem shift_term (j : ℤ) (n : ℕ) (x : F.space n) :
    symbols G hg j (((raising hf hg hd).delayed j).gr
      ((symbols F hf (j+1)).symm (F.term n x))) =
      G.term (1+n) ⟨d x.val,hd n x.val x.prop⟩ := by
  rw [shift_symbol,LinearEquiv.apply_symm_apply,hd.term]

end Natural

end BMSZ.AC.Filtered
