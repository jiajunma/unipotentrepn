import CombUnipotent.Analysis.OpenCellCompactExtensionBoundary

/-! # The topology of scalar sections on the open orbit -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {J H : Type*} [Group J] [Group H] {P : Subgroup J} {b : H →* J}

def cell (P : Subgroup J) (b : H →* J) : Set J := {x | ∃ t : P, ∃ h : H, x = t * b h}

theorem mem (t : P) (h : H) : t * b h ∈ cell P b := ⟨t,h,rfl⟩

theorem stable (t : P) (x : J) : t*x ∈ cell P b ↔ x ∈ cell P b := by
  constructor
  · rintro ⟨u,h,e⟩
    refine ⟨t⁻¹*u,h,?_⟩
    rw [Subgroup.coe_mul,mul_assoc,← e,Subgroup.coe_inv,inv_mul_cancel_left]
  · rintro ⟨u,h,rfl⟩
    exact ⟨t*u,h,(mul_assoc ..).symm⟩

def orbit (P : Subgroup J) (b : H →* J) (x : J) (z : P × H) : J := z.1*x*b z.2⁻¹

theorem orbit_mem (x : cell P b) (z : P × H) : orbit P b x z ∈ cell P b := by
  obtain ⟨x,⟨t,h,rfl⟩⟩ := x
  refine ⟨z.1*t,h*z.2⁻¹,?_⟩
  simp only [orbit,map_mul,Subgroup.coe_mul,mul_assoc]

variable [TopologicalSpace J] [IsTopologicalGroup J] [TopologicalSpace H] [IsTopologicalGroup H]

theorem orbit_open [BaireSpace J] [T2Space J] [SigmaCompactSpace P] [SigmaCompactSpace H]
    (ho : IsOpen (cell P b)) (hb : Continuous b) (x : cell P b) :
    IsOpenMap (orbit P b x) := by
  let : MulAction (P × H) (cell P b) := {
    smul := fun z y ↦ ⟨_,orbit_mem y z⟩
    one_smul := fun y ↦ Subtype.ext (by change orbit P b y 1 = _; simp [orbit])
    mul_smul := fun z w y ↦ Subtype.ext (by
      change orbit P b y (z*w) = orbit P b (orbit P b y w) z
      simp [orbit,mul_inv_rev,mul_assoc]) }
  have : BaireSpace (cell P b) := ho.baireSpace
  have : ContinuousSMul (P × H) (cell P b) :=
    ⟨(((continuous_subtypeVal.comp continuous_fst.fst).mul (continuous_subtypeVal.comp
      continuous_snd)).mul (hb.comp continuous_fst.snd.inv)).subtype_mk _⟩
  have : MulAction.IsPretransitive (P × H) (cell P b) := by
    constructor
    rintro ⟨_,⟨t,h,rfl⟩⟩ ⟨_,⟨u,g,rfl⟩⟩
    refine ⟨(u*t⁻¹,g⁻¹*h),Subtype.ext ?_⟩
    change orbit P b _ _ = _
    simp [orbit,mul_inv_rev,mul_assoc]
  exact ho.isOpenMap_subtypeVal.comp (isOpenMap_smul_of_sigmaCompact (G := P × H) x)

theorem inside [BaireSpace J] [T2Space J] [SigmaCompactSpace P] [SigmaCompactSpace H]
    (ho : IsOpen (cell P b)) (hb : Continuous b) {c : P → ℂ} (hc : Continuous c)
    {f : H → ℂ} (hf : Continuous f) {u : J → ℂ} (he : ∀ t : P, ∀ h, u (t*b h) = c t * f h)
    {x : J} (hx : x ∈ cell P b) : ContinuousAt u x := by
  have hl := orbit_open ho hb ⟨x,hx⟩
  change IsOpenMap (orbit P b x) at hl
  have h : Continuous (orbit P b x) :=
    ((continuous_subtypeVal.comp continuous_fst).mul continuous_const).mul
      (hb.comp continuous_snd.inv)
  have hh : Continuous (u ∘ orbit P b x) := by
    obtain ⟨t,g,rfl⟩ := hx
    have hm : Continuous fun z : P × H ↦ c (z.1*t) * f (g*z.2⁻¹) :=
      (hc.comp (continuous_fst.mul continuous_const)).mul
        (hf.comp (continuous_const.mul continuous_snd.inv))
    refine hm.congr ?_
    intro z
    simp only [Function.comp_apply,orbit]
    simpa only [map_mul,Subgroup.coe_mul,mul_assoc] using (he (z.1*t) (g*z.2⁻¹)).symm
  have e : orbit P b x 1 = x := by simp [orbit]
  have he := hh.tendsto (1 : P × H)
  rw [← tendsto_map'_iff,hl.map_nhds_eq h.continuousAt,Function.comp_apply,e] at he
  exact he

end Extension
end Compact
end BMSZ.Analysis.OpenCell
