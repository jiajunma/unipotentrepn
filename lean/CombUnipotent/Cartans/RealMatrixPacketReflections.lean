import CombUnipotent.Cartans.RealMatrixPacketIntegralTrace
import CombUnipotent.Cartans.RealParameterRegularBlock

/-! # It suffices to test the integral root reflections for the packet count -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Cartans Counting.RealMatrix Orbit
variable (P : Packet)

open JInduction RealTorus.Coherent RealTorus.Coherent.System Module

def reflections : Set P.G := P.matrixTable.incl ⁻¹' Signed.rootSteps (Signed.coordinates P)

theorem reflections_generate : Subgroup.closure P.reflections = ⊤ := by
  have hs : Signed.rootSteps (Signed.coordinates P) ⊆ Set.range P.matrixTable.incl := by
    intro w hw
    change w ∈ P.matrixTable.incl.range
    rw [← Signed.roots_generate (Signed.coordinates P)]
    exact Subgroup.subset_closure hw
  apply Subgroup.map_injective P.matrixTable.inj
  rw [reflections, MonoidHom.map_closure, Set.image_preimage_eq_of_subset hs,
    Signed.roots_generate, Subgroup.map_top]

variable {P} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ P.G V} (e : (realize P.whole).Equiv ρ)
  (r : P.matrixTable.C → ℕ)

include e in
theorem standard_iff_reflections :
    P.matrixCartans.Standard ↔ ∃ B : Basis P.matrixTable.Space ℂ V,
      ∀ g ∈ P.reflections, P.matrixTable.IntegralStep ρ B r g := by
  let _ := Module.Finite.equiv e.toLinearEquiv
  change P.matrixTable.Standard (realize P.whole) ↔ _
  rw [← P.matrixTable.standard_iff_integral_steps ρ r P.reflections_generate,
    P.matrixTable.standard_iff_integral_module, P.matrixTable.standard_iff_integral_module]
  exact ⟨fun ⟨u⟩ ↦ ⟨e.symm.trans u⟩,fun ⟨u⟩ ↦ ⟨e.trans u⟩⟩

include e in
theorem reduce_on_reflections (ht : P.Translation) (hf : P.Filtration)
    (ho : P.FamilyOrder) (hv : P.WeakDuals) (hg : P.GeometricCut)
    (B : Basis P.matrixTable.Space ℂ V)
    (hs : ∀ g ∈ P.reflections, P.matrixTable.IntegralStep ρ B r g) :
    Nat.card P.U = count P.xs P.s P.z P.i :=
  reduce_with_matrices ht hf ho hv hg ((standard_iff_reflections e r).mpr ⟨B,hs⟩)

end BMSZ.Theory.Packet
