import CombUnipotent.Theory.JAMSStableTests
import CombUnipotent.Theory.JAMSInvariantKernel
import CombUnipotent.Theory.JAMSCharacterTransport
import CombUnipotent.Theory.PrimitiveKernel

/-! # The stable annihilator on the original nonzero space and the cyclic kernel -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory

theorem kernel_eq_fixedKernel {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) {l : List ℤ}
    (hi : f.verma n l ≠ ⊤) (hχ : onGenerator (f.verma n l) χ) :
    f.kernel n l = fixedKernel χ := by
  apply Set.ext
  intro u
  constructor
  · intro hu
    obtain ⟨hu_inv, hu_rel⟩ := (kernel_iff_fixed l u).mp hu
    let z : Subalgebra.center ℂ (f.U n) := ⟨u, fixed_central hu_inv⟩
    refine ⟨z, rfl, hu_inv, ?_⟩
    exact (onGenerator_zero hi hχ z).mp hu_rel
  · rintro ⟨z, rfl, hz, h0⟩
    exact (kernel_iff_fixed l z.val).mpr
      ⟨hz, (onGenerator_zero hi hχ z).mpr h0⟩

theorem stablePart_vectors {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] (d : f.U n →ₐ[ℂ] Module.End ℂ V) (x : f.U n) :
    x ∈ stablePart (Annihilator.ideal d) ↔ ∀ g : f.fullGroup n, ∀ v, d (f.fullAction n g x) v =
      0 := by
  rw [mem_stablePart]
  simp only [Annihilator.mem]

end BMSZ.Theory.Paper.JAMS.Family
