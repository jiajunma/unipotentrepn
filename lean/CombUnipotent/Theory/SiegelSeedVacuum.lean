import CombUnipotent.Theory.SiegelSeedReal
import CombUnipotent.Theory.SiegelVacuumChart

/-! # The nowhere vanishing ambient vacuum and its compact translations -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

variable {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)

def vacuum (g : R.G) : ℂ := d.ambient.vacuum (g,1)

theorem vacuum_continuous : Continuous (vacuum d) :=
  (d.ambient.coeff_continuous _ _).comp (continuous_id.prodMk continuous_const)

theorem vacuum_ne (g : R.G) : vacuum d g ≠ 0 := by
  obtain ⟨ζ,hζ,h⟩ := (d.D₀.equalFrames (SiegelVacuum.copies d)).value (g,1)
  exact norm_pos_iff.mp ((h.abs hζ).symm ▸ Vacuum.coefficient_pos ..)

theorem vacuum_one : vacuum d 1 = 1 := Fock.vacuum_one _

theorem vacuum_inv (g : R.G) : vacuum d g⁻¹ = conj (vacuum d g) := by
  rw [vacuum,vacuum,Oscillator.vacuum_eq,Oscillator.vacuum_eq,
    ← (d.ambient.atPoint (g,1)).iso ((d.ambient.atPoint (g⁻¹,1)).op _),
    ← d.ambient.mul,show (g,(1:S.G)) * (g⁻¹,1) = 1 by simp,d.ambient.one,
    pairing_wave,pairing_wave,inner_conj_symm]

theorem vacuum_right {k : R.G} (hk : k ∈ R.native.K) (g : R.G) :
    vacuum d (g*k) = vacuum d k * vacuum d g := by
  have h := (Fock.vacuum_line d.D₀ (h := k) (g := 1) hk (Kernel.compact _).one_mem).1
  rw [vacuum,vacuum,vacuum,Oscillator.vacuum_eq,
    show (g*k,(1:S.G)) = (g,1)*(k,1) by simp,d.ambient.mul,h,Oscillator.vacuum_eq _ (g,1),
    pairing_wave,pairing_wave,map_smul,map_smul,inner_smul_right]

theorem vacuum_left {k : R.G} (hk : k ∈ R.native.K) (g : R.G) :
    vacuum d (k*g) = vacuum d k * vacuum d g := by
  have h := vacuum_right d (R.native.K.inv_mem hk) g⁻¹
  rw [← mul_inv_rev,vacuum_inv,vacuum_inv,vacuum_inv,← map_mul] at h
  exact (starRingEnd ℂ).injective h

theorem vacuum_real {g : R.G} (hg : reverse R * g * (reverse R)⁻¹ = g⁻¹) :
    conj (vacuum d g) = vacuum d g := by
  rw [← vacuum_inv,← hg,vacuum_right d (R.native.K.inv_mem (reverse_mem R)),
    vacuum_left d (reverse_mem R),← mul_assoc,
    ← vacuum_left d (R.native.K.inv_mem (reverse_mem R)),inv_mul_cancel,vacuum_one,one_mul]

end BMSZ.Theory.SiegelSeed
