import CombUnipotent.Theory.JAMSFullKernel
import CombUnipotent.Theory.JAMSLinearRows
import CombUnipotent.Theory.TypeAPacketDuflo

/-! # The greatest stable ideal on the linear family and its determinant cover -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis.SectionTen.InductionStep

theorem linear_greatest {n : ℕ} {l : List ℤ} (hl : l.length = n) :
    IsGreatest {I : TwoSidedIdeal (Family.linear.U n) | Over l I} (TypeAPacket.maximal (duflo
      Family.linear n) (linearChar n l)) := by
  exact greatest_over (f := Family.linear) (n := n) (l := l) (linearChar n l) (Set.ext (linear_kernel_iff hl))

theorem linear_unique_maximal {n : ℕ} {l : List ℤ} (hl : l.length = n) (I : TwoSidedIdeal
    (Family.linear.U n)) :
    Maximal (Over l) I ↔ I = TypeAPacket.maximal (duflo Family.linear n) (linearChar n l) := by
  have h := greatest_over (f := Family.linear) (l := l) (linearChar n l) (Set.ext fun u => linear_kernel_iff hl u)
  constructor
  · intro hi
    exact le_antisymm (h.2 hi.1) (hi.2 h.1 (h.2 hi.1))
  · intro hI
    rw [hI]
    exact ⟨h.1, fun _ hj _ ↦ h.2 hj⟩

theorem linear_covered_stable {n : ℕ} {l : List ℤ} (hl : l.length = n) (g : detCover n) {x :
    Family.linear.U n} (hx : x ∈ TypeAPacket.maximal (duflo Family.linear n) (linearChar n l)) :
    coveredAction n g x ∈ TypeAPacket.maximal (duflo Family.linear n) (linearChar n l) := by
  have h := greatest_over (f := Family.linear) (l := l) (linearChar n l) (Set.ext (linear_kernel_iff hl))
  exact ((covered_over l _).mp h.1).2.2 g x hx

theorem linear_adjoint_preserves {n : ℕ} {l : List ℤ} (hl : l.length = n) (a : Family.linear.U n
    ≃ₐ[ℂ] Family.linear.U n) (ha : Adjoint a) (x : Family.linear.U n) :
    a x ∈ TypeAPacket.maximal (duflo Family.linear n) (linearChar n l) ↔ x ∈ TypeAPacket.maximal
      (duflo Family.linear n) (linearChar n l) := by
  obtain ⟨g, rfl⟩ := (adjoint_iff (f := Family.linear) (n := n) a).mp ha
  have h := greatest_over (f := Family.linear) (n := n) (l := l)
    (linearChar n l) (Set.ext (linear_kernel_iff hl))
  have hs := ((over_iff_full (f := Family.linear) (n := n) l _).mp h.1).2.2
  constructor
  · intro hx
    have hy := hs g⁻¹ (Family.linear.fullAction n g x) hx
    have hcomp : Family.linear.fullAction n g⁻¹ (Family.linear.fullAction n g x) = x := by
      change (Family.linear.fullAction n g⁻¹ * Family.linear.fullAction n g) x = x
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [hcomp] at hy
    exact hy
  · intro hx
    exact hs g x hx

end BMSZ.Theory.Paper.JAMS.Family
