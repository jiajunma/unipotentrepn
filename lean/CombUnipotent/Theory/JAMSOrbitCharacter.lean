import CombUnipotent.Theory.JAMSOrbitIdeal

/-! # Restriction to the fixed algebra and independence of the central lift -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart

theorem fixedKernel_restriction {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) (u : f.U
    n) :
    u ∈ fixedKernel χ ↔ ∃ z : f.invariants n, z.val = u ∧ orbitCharacter χ z = 0 := by
  constructor
  · rintro ⟨a, rfl, ha, hz⟩
    exact ⟨⟨a.val, ha⟩, rfl, hz⟩
  · rintro ⟨a, rfl, hz⟩
    exact ⟨⟨a.val, fixed_central a.prop⟩, rfl, a.prop, hz⟩

theorem orbitIdeal_congr {f : Family} {n : ℕ} {χ ψ : TypeAPacket.Character (f.U n)} (h : ∀ z :
    Subalgebra.center ℂ (f.U n), z.val ∈ f.invariants n → χ z = ψ z) :
    orbitCharacter χ = orbitCharacter ψ ∧ orbitIdeal (orbitCharacter χ) = orbitIdeal
      (orbitCharacter ψ) := by
  have hη : orbitCharacter χ = orbitCharacter ψ := by
    apply AlgHom.ext
    intro z
    exact h ⟨z.val, fixed_central z.prop⟩ z.prop
  exact ⟨hη, congrArg (fun η : f.invariants n →ₐ[ℂ] ℂ ↦ orbitIdeal η) hη⟩

theorem linear_fixed_kernel {n : ℕ} {xs : DualPart} (h : Valid .A n xs) :
    Family.linear.kernel n (linearValues xs) = fixedKernel (linearChar n (linearValues xs)) := by
  ext u
  rw [partition_kernel_description h u]
  constructor
  · rintro ⟨z, hz, hχ⟩
    refine ⟨z, hz, ?_, hχ⟩
    rw [linear_invariants_eq_center n]
    exact z.prop
  · rintro ⟨z, hz, hmem, hχ⟩
    exact ⟨z, hz, hχ⟩

end BMSZ.Theory.Paper.JAMS.Family
