import CombUnipotent.LeviExtension.WittStabilizer
import CombUnipotent.LeviExtension.BaseInvariant

/-! # The invariant algebra for a real isotropic plane on the entire cover -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit

variable {G : Type} [Group G] {s : Cover G Q}

/-- The compact Levi in the given classical cover. -/
def levi (s : Cover G Q) (E : Submodule ℂ V) : Subgroup G where
  carrier := {g | E.map (s.rep g).toLinearMap = E}
  one_mem' := by
    rw [Set.mem_ofPred,map_one]
    exact Submodule.map_id _
  mul_mem' := by
    intro g k hg hk
    simp only [Set.mem_ofPred] at *
    rw [map_mul]
    change E.map ((s.rep g).toLinearMap.comp (s.rep k).toLinearMap) = _
    rw [Submodule.map_comp,hk,hg]
  inv_mem' := by
    intro g hg
    rw [Set.mem_ofPred] at *
    have hc : (s.rep g⁻¹).toLinearMap.comp (s.rep g).toLinearMap = LinearMap.id := by
      rw [map_inv]
      exact LinearMap.ext fun v ↦ (s.rep g).symm_apply_apply v
    calc
      _ = (E.map (s.rep g).toLinearMap).map (s.rep g⁻¹).toLinearMap := by rw [hg]
      _ = E := by rw [← Submodule.map_comp,hc,Submodule.map_id]

theorem fixes_iff_levi (s : Cover G Q) (k : G) :
    fixes s (grading hE) k ↔ k ∈ levi s E :=
  centralizes_iff hE (s.compact k)

theorem levi_invariants (hs : ClassicalCover s) (f : G → ℂ) :
    f ∈ orbitAlgebra s (grading hE) ↔
      f ∈ CoverRing.ring s ∧ ∀ k h, h ∈ levi s E → f (k*h) = f k := by
  rw [stabilizer_invariants hs _ (grading_real hE)]
  simp only [fixes_iff_levi]

end BMSZ.Theory.LeviExtension.CompactBase
