import CombUnipotent.Cartans.RealParameterWeyl
import CombUnipotent.CountingProof.LatticeIndex

/-! # The integral subgroup in the actual half-integral infinitesimal character -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit Symbols Cartans CartanSp Roots
variable {xs : DualPart} {s : Analysis.Kind} {G : Type} [Group G]
  {T : OrbitTable G} {D : G ≃* integralPair xs s} (E : Coordinates T D)

theorem display_read (v : T.ambient) : display E v = Roots.blocks (E.read v) := rfl

theorem in_range (v : T.ambient) :
    v ∈ T.incl.range ↔ (E.read v).1 ∈ weyl _ (badType (.classical s)) ∧
        (E.read v).2 ∈ weyl _ (goodIntegral (.classical s)) := by
  have hd : ∀ w : Cross (AxisB xs s) (AxisG xs s),
      (∃ z : integralPair xs s, CartanSp.restrict xs s z = w) ↔
        w.1 ∈ weyl _ (badType (.classical s)) ∧
        w.2 ∈ weyl _ (goodIntegral (.classical s)) := by
    intro w
    have hb : Continuation.factorGroup (Bpart xs s) =
        weyl _ (badType (.classical s)) := by cases s <;> rfl
    have hg : Continuation.factorGroup (Gpart xs s) =
        weyl _ (goodIntegral (.classical s)) := by cases s <;> rfl
    rw [← hb, ← hg]
    exact ⟨fun ⟨z,hz⟩ ↦ hz ▸ ⟨z.1.property,z.2.property⟩,
      fun ⟨b,g⟩ ↦ ⟨(⟨_,b⟩,⟨_,g⟩),rfl⟩⟩
  rw [← hd]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨D g, (E.integral g).symm⟩
  · rintro ⟨z,hz⟩
    exact ⟨D.symm z, E.inj (by rw [E.integral, D.apply_symm_apply, hz])⟩

theorem display_mem (v : T.ambient) :
    display E v ∈ integralW (ambient (.classical s)) (infinitesimal xs s) ↔
      v ∈ T.incl.range := by
  rw [display_read, integral_group, blocks_mem, in_range E]

theorem integral_image :
    T.incl.range.map (display E) = integralW (ambient (.classical s)) (infinitesimal xs s) := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact (display_mem E _).mpr hv
  · rw [integral_group]
    rintro _ ⟨w,hw,rfl⟩
    have hv : allowed xs s w := by
      rintro (rfl|rfl) <;>
        exact (joint_iff _).mpr ((mem_even.mp hw.1).trans (mem_even.mp hw.2).symm)
    obtain ⟨v,rfl⟩ := (E.range w).mpr hv
    exact ⟨v,(in_range E v).mpr hw,display_read _ _⟩

def rootSteps : Set T.ambient :=
  {v | Roots.Integral (ambient (.classical s)) (infinitesimal xs s) (display E v)}

theorem roots_generate : Subgroup.closure (rootSteps E) = T.incl.range := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    exact fun v hv ↦ (display_mem E v).mp (Subgroup.subset_closure hv)
  · apply (Subgroup.map_le_map_iff_of_injective (display_injective E)).mp
    rw [integral_image, integralW]
    apply (Subgroup.closure_le _).mpr
    intro w hw
    have hi : w ∈ T.incl.range.map (display E) := by
      rw [integral_image]
      exact Subgroup.subset_closure hw
    obtain ⟨v,_,rfl⟩ := hi
    exact ⟨v,Subgroup.subset_closure hw,rfl⟩

end BMSZ.Counting.RealTorus.Coherent.Signed
