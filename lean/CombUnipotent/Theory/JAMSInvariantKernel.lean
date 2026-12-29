import CombUnipotent.Theory.JAMSCentrality
import CombUnipotent.Theory.JAMSOrbitTranslation
import CombUnipotent.Theory.JAMSFullGroupTests

/-! # The kernel in the full fixed algebra and its linear specialization -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Analytic
open scoped Matrix.Norms.Operator

theorem kernel_iff_fixed {f : Family} {n : ℕ} (l : List ℤ) (u : f.U n) :
    u ∈ f.kernel n l ↔ u ∈ f.invariants n ∧ u ∈ f.verma n l := by
  constructor
  · intro hu
    exact ⟨(invariants_iff u).mpr hu.2.1, hu.2.2⟩
  · intro hu
    exact ⟨fixed_central hu.1, (invariants_iff u).mp hu.1, hu.2⟩

theorem covered_kernel {n : ℕ} (l : List ℤ) (u : Family.linear.U n) :
    u ∈ Family.linear.kernel n l ↔ (∀ g : detCover n, coveredAction n g u = u) ∧ u ∈
      Family.linear.verma n l := by
  constructor
  · intro hu
    have hinv : u ∈ Family.linear.invariants n :=
      (invariants_iff u).mpr hu.2.1
    exact ⟨(covered_fixed u).mp hinv, hu.2.2⟩
  · rintro ⟨hfix, hverma⟩
    have hinv : u ∈ Family.linear.invariants n := (covered_fixed u).mpr hfix
    exact ⟨fixed_central hinv, (invariants_iff u).mp hinv, hverma⟩

theorem central_curve_fixed {f : Family} {n : ℕ} (x : f.Lie n) {u : f.U n} (hu : u ∈
    Subalgebra.center ℂ (f.U n)) (t : ℂ) :
    curve x u t = u := by
  exact (constant_from_translates (p := curve x u)
    (fun s => curve_shift_zero x u (curve_central_zero x hu) s) t).trans (curve_zero x u)

theorem linear_invariants_eq_center (n : ℕ) :
    Family.linear.invariants n = Subalgebra.center ℂ (Family.linear.U n) := by
  ext u
  constructor
  · intro hu
    exact fixed_central hu
  · intro hu
    apply linear_exp_fixed u
    intro x t
    exact (constant_from_translates (p := curve x u)
      (fun s ↦ curve_shift_zero x u (curve_central_zero x hu) s) t).trans
      (curve_zero x u)

end BMSZ.Theory.Paper.JAMS.Family
