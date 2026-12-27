import CombUnipotent.Analysis.IntegralLeviNormalize
import CombUnipotent.Analysis.IntegralMarkCharacterWeights

/-! # Recording the actual signs on the active orthogonal entries -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical
universe u
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type u} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}

open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {b : Kind}

namespace ScalarRows
variable (R : ScalarRows s y η χ) (T : RowTests s y)

def weight (E : ILS) (n : ℕ) (a : ℂ) : ℤ :=
  if cell E n a = 0 then 0 else if a = 1 then R.p n else R.q n

def flags (E : ILS) (j : T.rows) : Bool :=
  decide ((-1:ℂ) ^ R.weight E j.val.1 j.val.2 = -1)

omit [FiniteDimensional ℂ W] in
theorem flags_bit (E : ILS) (j : T.rows) :
    bit (R.flags T E j) = (-1:ℂ)^R.weight E j.val.1 j.val.2 := by
  have h : (-1:ℂ)^R.weight E j.val.1 j.val.2 = 1 ∨
      (-1:ℂ)^R.weight E j.val.1 j.val.2 = -1 := by
    rw [← sq_eq_one_iff,pow_two,← mul_zpow,neg_mul_neg,one_mul,one_zpow]
  rcases h with h|h <;> norm_num [bit,flags,h]

omit [FiniteDimensional ℂ W] in
theorem recorded (he : Fits D y E) (n : ℕ) (a : ℂ)
    (hd : D.d = (-1:ℂ)^n) (ha : a = 1 ∨ a = -1) :
    (-1:ℂ) ^ R.weight E n a = signBit (cell (diagram T E (R.flags T E)) n a) := by
  by_cases h : (n,a) ∈ T.rows
  · exact ((diagram_bit T he (R.flags T E) ⟨_,h⟩).trans (R.flags_bit T E _)).symm
  have hw : R.weight E n a = 0 := by
    by_cases hz : cell E n a = 0
    · rw [weight,ite_eq_left hz]
    have hh : D.ε ≠ D.d := fun hh ↦ h ((T.active _).mpr ⟨hd,hh.trans hd,ha,
      by rw [← he _ _ ha];exact Int.natAbs_pos.mpr hz⟩)
    obtain ⟨h₁,h₂⟩ := R.inactive n (.inr ⟨hd,hh⟩)
    simp [weight,h₁,h₂]
  rw [hw,zpow_zero,diagram_cell _ _ _ _ ha,flag,dite_eq_right h]
  simp [entry,signBit]

def reading (he : Fits D y E) : Reading s y (diagram T E (R.flags T E)) η χ where
  support := Finset.range R.l
  power := R.weight E
  zero n h a := by
    obtain ⟨h₁,h₂⟩ := R.inactive n (.inl (le_of_not_gt (mt Finset.mem_range.mpr h)))
    simp [weight,h₁,h₂]
  formula i hi := by
    rw [R.formula i hi]
    congr 1
    refine Finset.prod_congr rfl (fun n _ ↦ ?_)
    congr 1
    · by_cases hz : cell E n 1 = 0
      · rw [Characters.row_empty hi he (.inl rfl) hz,one_zpow,one_zpow]
      simp [weight,hz]
    by_cases hz : cell E n (-1) = 0
    · rw [Characters.row_empty hi he (.inr rfl) hz,one_zpow,one_zpow]
    simp [weight,hz,show (-1:ℂ) ≠ 1 by norm_num]
  marked := R.recorded T he

end ScalarRows

theorem levi_reading (hr : Realizes D b) (hy : y ∈ D.p) (hn : IsNilpotent y)
    (hc : Correction s η) (ha : d.Algebraic) (L : Line d y χ) :
    ∃ (E : ILS), Nonempty (Reading s y E η χ) ∧ Fits D y E ∧ MYD.Typed b E := by
  obtain ⟨R⟩ := scalar_rows hr hy hn hc ha L
  obtain ⟨T⟩ := row_tests s hy hn
  have he := read_matrix D R.nil
  exact ⟨_,⟨R.reading T he⟩,diagram_fits T he _,diagram_typed T hr hy he _⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle
