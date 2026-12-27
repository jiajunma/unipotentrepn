import CombUnipotent.Theory.CentralDuflo
import CombUnipotent.Theory.PrimitiveKernel
import CombUnipotent.Theory.PacketDet
import CombUnipotent.Unitary.Infinitesimal

/-! # The central kernel and the ideal in JAMS (2.2) for type A -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

variable {R E : Type} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]

theorem over_iff (χ : Character R) (d : R →ₐ[ℂ] Module.End ℂ E) :
    Over χ (Annihilator.ideal d) ↔ Infinitesimal d (Subalgebra.center ℂ R).val χ := by
  constructor
  · intro h z v
    have hz : χ (z - algebraMap ℂ _ (χ z)) = 0 := by rw [map_sub,AlgHom.commutes]; exact sub_self _
    have he := Annihilator.mem.mp (h _ hz) v
    change d (z.val - algebraMap ℂ R (χ z)) v = 0 at he
    rw [map_sub,LinearMap.sub_apply,AlgHom.commutes,sub_eq_zero] at he
    exact he
  · intro h z hz
    apply Annihilator.mem.mpr
    intro v
    have hv := h z v
    rw [hz,zero_smul] at hv
    exact hv

theorem kernel_iff [Nontrivial E] (u : Duflo R) (χ : Character R)
    (d : R →ₐ[ℂ] Module.End ℂ E) :
    (∀ r ∈ maximal u χ, ∀ x, d r x = 0) ↔ Annihilator.ideal d = maximal u χ := by
  rw [← Annihilator.maximal (d := d) (maximal_spec u χ).1]
  exact ⟨fun h _ hr ↦ Annihilator.mem.mpr (h _ hr),
    fun h _ hr ↦ Annihilator.mem.mp (h hr)⟩

theorem annihilator_iff (u : Duflo R) (χ : Character R) (d : R →ₐ[ℂ] Module.End ℂ E) :
    Annihilator.ideal d = maximal u χ ↔
      Infinitesimal d (Subalgebra.center ℂ R).val χ ∧ IsCoatom (Annihilator.ideal d) := by
  rw [← over_iff]
  constructor
  · intro h
    rw [h]
    exact (maximal_spec u χ).symm
  · intro h
    exact (u χ).unique h.symm (maximal_spec u χ)

end BMSZ.Theory.TypeAPacket
