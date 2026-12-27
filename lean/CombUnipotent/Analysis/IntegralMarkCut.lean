import CombUnipotent.Analysis.IntegralMarkCell

/-! # The first-row cut as a test on the removed and surviving signs -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}

def PositiveDeletion (C : ClassicalSpace V) (D : ClassicalSpace W) (f : V →ₗ[ℂ] W) (E : ILS) :=
  ∀ b : ℂ, b = 1 ∨ b = -1 → 0 < finrank ℂ (removed C D f b) → signBit (cell E 0 b) = 1

def EqualSigns (E R : ILS) :=
  ∀ n b, b = 1 ∨ b = -1 → cell R n b ≠ 0 →
    signBit (cell E n b) = signBit (cell R n b)

theorem eq_bit {x y : ℤ} (h : x.natAbs = y.natAbs) :
    x = y ↔ (y ≠ 0 → signBit x = signBit y) := by
  unfold signBit
  split_ifs <;> norm_num <;> omega

theorem min_bit {x y : ℤ} {d : ℕ} (h : x.natAbs = y.natAbs + d) :
    min x 0 = min y 0 ↔
      (0 < d → signBit x = 1) ∧ (y ≠ 0 → signBit x = signBit y) := by
  unfold signBit
  split_ifs <;> norm_num <;> omega

theorem eq_negMark :
    negMark E = negMark R ↔
      ∀ a, a = 1 ∨ a = -1 → min (cell E 0 a) 0 = min (cell R 0 a) 0 := by
  rw [negMark,negMark,Prod.ext_iff]
  constructor
  · rintro ⟨h,k⟩ a _
    rw [cell_zero,cell_zero]
    split <;> assumption
  · intro h
    exact ⟨by simpa [cell_zero] using h 1 (.inl rfl),
      by simpa [cell_zero,show (-1:ℂ) ≠ 1 by norm_num] using h (-1) (.inr rfl)⟩

omit [FiniteDimensional ℂ W] in
theorem cutMarks_test
    (h : ∀ n a, a = 1 ∨ a = -1 → (cell E n a).natAbs = (cell R n a).natAbs +
      if n = 0 then finrank ℂ (removed C D f a) else 0) :
    CutMarks E R ↔ PositiveDeletion C D f E ∧ EqualSigns E R := by
  have h₀ (a : ℂ) (ha : a = 1 ∨ a = -1) :
      min (cell E 0 a) 0 = min (cell R 0 a) 0 ↔
      (0 < finrank ℂ (removed C D f a) → signBit (cell E 0 a) = 1) ∧
      (cell R 0 a ≠ 0 → signBit (cell E 0 a) = signBit (cell R 0 a)) :=
    min_bit (by simpa using h 0 a ha)
  have hs (n : ℕ) (a : ℂ) (ha : a = 1 ∨ a = -1) :
      cell E.tail n a = cell R.tail n a ↔
      (cell R (n+1) a ≠ 0 → signBit (cell E (n+1) a) = signBit (cell R (n+1) a)) := by
    rw [cell_tail,cell_tail]
    exact eq_bit (by simpa using h (n+1) a ha)
  rw [CutMarks,eq_negMark,marked_eq]
  simp only [cell_eq]
  constructor
  · rintro ⟨hh,ht⟩
    refine ⟨fun a ha ↦ ((h₀ a ha).mp (hh a ha)).1,?_⟩
    rintro (_|n) a ha
    · exact ((h₀ a ha).mp (hh a ha)).2
    exact (hs n a ha).mp (ht n a ha)
  rintro ⟨hh,ht⟩
  exact ⟨fun a ha ↦ (h₀ a ha).mpr ⟨hh a ha,ht 0 a ha⟩,fun n a ha ↦ (hs n a ha).mpr (ht _ _ ha)⟩

theorem Fits.compatible (hE : Fits D (C.momentRight D f) E)
    (hF : Fits C (C.momentLeft D f) F) (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (γ : RootType) (w : Signs) :
    Theta.Compatible γ w E F ↔
      HeadOK γ F ∧ PositiveDeletion C D f E ∧ EqualSigns E (inverseTail γ w F) := by
  rw [compatible_iff]
  refine and_congr_right fun _ ↦ cutMarks_test (fun n a ha ↦ ?_)
  rw [inverse_width,hE.width hF hd hf hk n ha]

end BMSZ.ClassicalSpace.PolarOrbit
