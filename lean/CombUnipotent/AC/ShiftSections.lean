import CombUnipotent.AC.Graded

/-! # Linear maps of positive filtration degree on homogeneous symbols -/

noncomputable section
namespace BMSZ.AC.Symbols
open Module Analysis.SectionTen.Moment
open scoped Classical

variable {V W X Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {S : Layers W Y} {F : Layers V X}

variable {f : Y →ₗ[ℂ] X} {k : ℕ}

/-- A linear map of degree at most k. -/
def Shift (S : Layers W Y) (F : Layers V X) (k : ℕ) (f : Y →ₗ[ℂ] X) : Prop :=
  ∀ n y, y ∈ S.space n → f y ∈ F.space (k+n)

namespace Shift
variable (h : Shift S F k f)

theorem initial (z : S.sections) : z.val 0 = 0 := by
  have hz := z.prop.1 0
  rwa [S.start,Submodule.mem_bot] at hz

/-- Truncated subtraction is harmless since the initial term is zero. -/
def sections : S.sections →ₗ[ℂ] F.sections where
  toFun z := ⟨fun n ↦ f (z.val (n-k)),by
    obtain ⟨t,ht⟩ := z.prop.2
    refine ⟨fun n ↦ ?_,k+t,fun n hn ↦ ?_⟩
    · by_cases hn : k ≤ n
      · exact F.mono (by omega : k+(n-k) ≤ n) (h _ _ (z.prop.1 (n-k)))
      · dsimp only
        rw [Nat.sub_eq_zero_of_le (by omega),initial z,map_zero]
        exact (F.space n).zero_mem
    · dsimp only
      rw [ht _ (by omega),map_zero]⟩
  map_add' z w := Subtype.ext (funext fun n ↦ map_add f (z.val (n-k)) (w.val (n-k)))
  map_smul' c z := Subtype.ext (funext fun n ↦ map_smul f c (z.val (n-k)))

def graded : S.Gr →ₗ[ℂ] F.Gr :=
  S.lower.mapQ F.lower h.sections (by
    intro z hz n
    change f (z.val (n+1-k)) ∈ F.space n
    by_cases hn : k ≤ n
    · rw [show n+1-k = n-k+1 by omega]
      exact F.mono (by omega : k+(n-k) ≤ n) (h _ _ (hz (n-k)))
    rw [Nat.sub_eq_zero_of_le (by omega),initial z,map_zero]
    exact (F.space n).zero_mem)

include h

theorem mk (z : S.sections) :
    h.graded (S.lower.mkQ z) = F.lower.mkQ (h.sections z) := rfl

theorem term (n : ℕ) (x : S.space n) :
    h.graded (S.term n x) = F.term (k+n) ⟨f x.val,h n _ x.prop⟩ := by
  change F.lower.mkQ (h.sections (S.pureSection n x)) = F.lower.mkQ _
  apply congrArg F.lower.mkQ
  apply Subtype.ext
  funext m
  change f (if m-k = n then x.val else 0) = if m = k+n then f x.val else 0
  by_cases hm : k ≤ m
  · by_cases he : m = k+n
    · rw [ite_eq_left (by omega : m-k = n),ite_eq_left he]
    rw [ite_eq_right (by omega : m-k ≠ n),ite_eq_right he,map_zero]
  rw [ite_eq_right (by omega : m ≠ k+n)]
  split
  · have hx : x.val ∈ S.space 0 := S.mono (by omega : n ≤ 0) x.prop
    rw [S.start,Submodule.mem_bot] at hx
    rw [hx,map_zero]
  exact map_zero _

theorem kills {U : Submodule ℂ Y} (hu : ∀ y ∈ U, f y = 0) (z : S.sections)
    (hz : ∀ n, z.val n ∈ U) : h.graded (S.lower.mkQ z) = 0 := by
  rw [h.mk]
  have he : h.sections z = 0 := by
    apply Subtype.ext
    funext n
    exact hu _ (hz (n-k))
  rw [he,map_zero]

end Shift

end BMSZ.AC.Symbols
