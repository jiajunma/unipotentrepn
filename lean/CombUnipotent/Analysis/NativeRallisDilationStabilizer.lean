import CombUnipotent.Analysis.NativeRallisDilationStack

/-! # The two block transformation laws on the compact stabilizer -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

open Theory Theory.SiegelLength Theory.SiegelSeed
open scoped Matrix
namespace DilationCoordinates

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ι : Type} [Fintype ι] [DecidableEq ι]


abbrev wall (u : F.Coordinates k) := u.frame.native.large.comap R.native.K.subtype

variable (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X)

theorem bottom_zero (g : R.G) :
    bottom e g = 0 ↔ g ∈ u.frame.native.large := by
  have h : g ∈ u.frame.native.large ↔ lin (bottom e g) = 0 := by
    rw [bottom_lin,← stabilizes_iff,inv_mem_iff]
  rw [h]
  constructor
  · intro h₀
    rw [h₀]
    apply ContinuousLinearMap.ext
    intro x
    change Matrix.toLin' 0 x = 0
    rw [map_zero,LinearMap.zero_apply]
  intro h₀
  apply Matrix.toLin'.injective
  rw [map_zero]
  exact LinearMap.ext (fun x ↦ DFunLike.congr_fun h₀ x)

theorem on_wall (m : wall u) (x y) :
    ((axes e).symm ((rep R m.val.val).val (axes e (x,y)))).2 =
      top e m.val.val⁻¹ *ᵥ y := by
  have h (v) : (rep R m.val.val).val (e v).val =
      axes e (top e m.val.val⁻¹ *ᵥ v,0) := by
    have he := column e m.val.val⁻¹ v
    rwa [inv_inv,(bottom_zero e m.val.val⁻¹).mpr (inv_mem m.prop),Matrix.zero_mulVec] at he
  have hl (v) : R.space.L ((rep R m.val.val).val v) =
      (rep R m.val.val).val (R.space.L v) := m.val.prop.2 v
  rw [axes_apply,map_add,← hl,h,h,axes_turn,map_add,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply,Prod.snd_add,zero_add]

theorem reversed (m : wall u) (z : R.native.K) :
    bottom e (m.val*z).val⁻¹ = top e m.val.val⁻¹ * bottom e z.val⁻¹ := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have h := congrArg Prod.snd (pair_apply e (m.val*z).val⁻¹ v)
  have he := column e z.val⁻¹ v
  rw [inv_inv] at he
  rw [inv_inv,Subgroup.coe_mul,map_mul,Subgroup.coe_mul,mul_apply_eq_comp,he,on_wall] at h
  change _ = (_ * _ : Matrix ι ι ℂ) *ᵥ v
  rw [← Matrix.mulVec_mulVec]
  exact h

theorem cancel (m : wall u) (z : R.native.K) (T : R.V →ₗ[ℂ] (ι → ℂ)) :
    (graph e).block T (m.val*z).val * top e m.val.val⁻¹ = (graph e).block T z.val := by
  let p : u.frame.native.large := ⟨m.val.val,m.prop⟩
  change (graph e).block T (p.val*z.val) * top e p⁻¹.val = _
  rw [top_parabolic,← SiegelGraph.Frame.product,Subgroup.coe_inv,inv_mul_cancel_left]

theorem height_fixed (m : wall u) (z : R.native.K) :
    height e (m.val*z) = height e z := by
  let p : u.frame.native.large := ⟨m.val.val,m.prop⟩
  have he := Extension.on_compact u.frame.native.closed_large continuous_subtypeVal
    (u.frame.native.siegel.complexDet_cont u.frame.native.paper) m⁻¹
  have hh : ‖((graph e).action p⁻¹).det‖ = 1 :=
    (congrArg norm ((graph e).det p⁻¹)).trans he
  change ‖((graph e).block _ (p.val*z.val)).det‖ = _
  rw [SiegelGraph.Frame.product, Matrix.det_mul,norm_mul,hh,mul_one]
  rfl

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
