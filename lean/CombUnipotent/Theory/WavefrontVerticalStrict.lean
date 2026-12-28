import CombUnipotent.Theory.WavefrontVerticalDiagonal

/-! # The strictly triangular projection annihilates the block diagonal -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

theorem keep_strict (h : T ∈ Levi.strict C P) : keepBlocks hp T = 0 := by
  have h₁ (x : P) : (hp.coordinates.symm (T x)).1 = 0 := by
    rw [h.2.1 x x.prop,map_zero]
    rfl
  have h₂ (x : middle C P) : (hp.coordinates.symm (T x)).2.1 = 0 := by
    let p : P := ⟨_,h.2.2 x (middle_le C P x.prop)⟩
    have he : hp.coordinates (p,0,0) = T x := by simp [coordinates_apply,p]
    rw [← he,LinearEquiv.symm_apply_apply]
  have h₃ (x : opposite C P) : (hp.coordinates.symm (T x)).2.2 = 0 := by
    obtain ⟨a,b,he⟩ := hp.split_perp (Levi.strict_range h x)
    have e : hp.coordinates (a,b,0) = T x := by simp [coordinates_apply,he]
    rw [← e,LinearEquiv.symm_apply_apply]
  ext x
  change blockPart hp _ x = 0
  simp only [blockPart,coe_mk,AddHom.coe_mk,h₁,h₂,h₃]
  exact map_zero hp.coordinates

def offDiagonal : Chart V →L[ℂ] Chart V :=
  toContinuousLinearMap (chart.toLinearMap.comp
    ((LinearMap.id - keepBlocks hp).comp chart.symm.toLinearMap))

theorem offDiagonal_block {x : Chart V} (hx : Block hp x) (v : Vertical C P) :
    offDiagonal hp (x + chart v.R) = chart v.R := by
  obtain ⟨A,Y,ha⟩ := hx.2
  change chart (chart.symm (x + chart v.R) - keepBlocks hp (chart.symm (x + chart v.R))) = _
  apply congrArg chart
  simp only [map_add,LinearEquiv.symm_apply_apply,ha,keep_diagonal,keep_strict hp v.strict]
  abel

end BMSZ.Theory.WavefrontRow.Incidence.Germs
