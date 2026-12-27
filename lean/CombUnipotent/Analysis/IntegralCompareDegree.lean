import CombUnipotent.Analysis.IntegralThetaCompact

/-! # Integer levels of a good filtration and finite sequences -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {F G : Layers V X}

def level (F : Layers V X) (i : ℤ) := F.space i.toNat

theorem level_mono (F : Layers V X) : Monotone F.level :=
  fun _ _ h ↦ F.mono (Int.toNat_le_toNat h)

theorem level_zero (F : Layers V X) {i : ℤ} (h : i ≤ 0) : F.level i = ⊥ := by
  rw [level,Int.toNat_eq_zero.mpr h,F.start]

@[simp] theorem level_nat (F : Layers V X) (n : ℕ) : F.level n = F.space n := by
  simp [level]

def readZ (z : F.sections) (i : ℤ) := z.val i.toNat

@[simp] theorem readZ_nat (z : F.sections) (n : ℕ) : readZ z n = z.val n := by
  simp [readZ]

theorem readZ_zero (z : F.sections) {i : ℤ} (hi : i ≤ 0) : readZ z i = 0 := by
  rw [readZ,Int.toNat_eq_zero.mpr hi,degree_zero]

theorem readZ_high (z : F.sections) : ∃ N : ℤ, ∀ i ≥ N, readZ z i = 0 := by
  obtain ⟨N,hN⟩ := z.prop.2
  exact ⟨N,fun i hi ↦ hN i.toNat (by omega)⟩

theorem readZ_shift (z : F.sections) (a : Coordinate V) (i : ℤ) :
    readZ (F.shift a z) i = F.act a (readZ z (i-1)) := by
  rcases le_or_gt i 0 with h|h
  · rw [readZ_zero _ h,readZ_zero _ (by omega : i-1 ≤ 0),map_zero]
  · unfold readZ
    rw [show i.toNat = (i-1).toNat+1 by omega]
    rfl

theorem lower_iff (z : F.sections) :
    z ∈ F.lower ↔ ∀ i : ℤ, readZ z i ∈ F.level (i-1) := by
  constructor
  · intro h i
    rcases le_or_gt i 0 with hi|hi
    · rw [readZ_zero _ hi]
      exact Submodule.zero_mem _
    · unfold readZ
      rw [show i.toNat = (i-1).toNat+1 by omega]
      exact h _
  · intro h n
    simpa [readZ,level] using h (n+1 : ℕ)

end BMSZ.Analysis.SectionTen.Moment.Layers
