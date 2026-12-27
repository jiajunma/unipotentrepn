import CombUnipotent.Analysis.IntegralCompareDegree

/-! # A common lift of two graded classes with a prescribed shift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {F G : Layers V X}
variable {k l : ℤ} {x x' : F.Gr} {y y' : G.Gr}

/-- A pair of graded classes represented by one sequence, shifted by k. -/
def Related (F G : Layers V X) (k : ℤ) (x : F.Gr) (y : G.Gr) :=
  ∃ z : F.sections, ∃ w : G.sections, F.lower.mkQ z = x ∧ G.lower.mkQ w = y ∧
    ∀ i : ℤ, readZ z i = readZ w (i+k)

theorem Related.swap (h : F.Related G k x y) : G.Related F (-k) y x := by
  obtain ⟨z,w,rfl,rfl,h⟩ := h
  exact ⟨w,z,rfl,rfl,fun i ↦ by rw [h,neg_add_cancel_right]⟩

theorem related_swap : F.Related G k x y ↔ G.Related F (-k) y x := by
  refine ⟨Related.swap,fun h ↦ ?_⟩
  simpa using h.swap

def Fits (z : F.sections) (G : Layers V X) (k : ℤ) :=
  ∀ i : ℤ, readZ z i ∈ G.level (i+k)

theorem Fits.mono {z : F.sections} (h : Fits z G k) (hl : k ≤ l) : Fits z G l :=
  fun i ↦ G.level_mono (add_le_add_right hl _) (h i)

theorem Fits.lift {z : F.sections} (h : Fits z G k) :
    ∃ w : G.sections, ∀ i : ℤ, readZ z i = readZ w (i+k) := by
  obtain ⟨N,hN⟩ := readZ_high z
  let w : G.sections := ⟨fun n ↦ readZ z (n-k), by
    refine ⟨fun n ↦ ?_,(N+k).toNat,fun n hn ↦ hN _ (by omega)⟩
    simpa only [sub_add_cancel,level_nat] using h (n-k)⟩
  refine ⟨w,fun i ↦ ?_⟩
  rcases le_or_gt (i+k) 0 with hi|hi
  · rw [readZ_zero _ hi]
    have h₀ := h i
    rw [G.level_zero hi] at h₀
    exact h₀
  · change _ = readZ z (((i+k).toNat:ℤ)-k)
    rw [Int.toNat_of_nonneg hi.le,add_sub_cancel_right]

theorem related_some :
    (∃ y, F.Related G k x y) ↔ ∃ z : F.sections, F.lower.mkQ z = x ∧ Fits z G k := by
  constructor
  · rintro ⟨y,z,w,rfl,rfl,h⟩
    exact ⟨z,rfl,fun i ↦ by rw [h]; exact w.prop.1 _⟩
  · rintro ⟨z,rfl,h⟩
    obtain ⟨w,hw⟩ := h.lift
    exact ⟨_,z,w,rfl,rfl,hw⟩

theorem related_zero_iff : F.Related G k x 0 ↔ ∃ y, F.Related G (k-1) x y := by
  rw [related_some]
  constructor
  · rintro ⟨z,w,rfl,hw,h⟩
    have he := (lower_iff w).mp (G.lower.ker_mkQ ▸ LinearMap.mem_ker.mpr hw)
    exact ⟨z,rfl,fun i ↦ by rw [h,← add_sub_assoc]; exact he _⟩
  · rintro ⟨z,rfl,h⟩
    obtain ⟨w,hw⟩ := (h.mono (show k-1 ≤ k by omega)).lift
    refine ⟨z,w,rfl,(Submodule.Quotient.mk_eq_zero _).mpr ((lower_iff w).mpr ?_),hw⟩
    intro i
    have hi := h (i-k)
    rwa [hw,sub_add_cancel,show i-k+(k-1) = i-1 by omega] at hi

end BMSZ.Analysis.SectionTen.Moment.Layers
