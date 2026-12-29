import CombUnipotent.Analysis.NativeRallisDilationGraph

/-! # A single dilation on the native twofold cover -/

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


def stretch (u : F.Coordinates k) : u.frame.native.large := by
  let D := nativeFrame u.frame.native
  refine ⟨SiegelSeed.lift (D.dilate (Real.log 2)), ?_⟩
  rw [u.frame.native.parabolic]
  intro x hx
  change (rep R (SiegelSeed.lift (D.dilate (Real.log 2)))).val x ∈ D.X
  rw [projects]
  change D.scale (Real.log 2) x ∈ D.X
  rw [D.scale_X _ hx]
  exact D.X.smul_mem _ hx

theorem stretch_rep (u : F.Coordinates k) (n : ℕ) :
    rep R ((stretch u).val ^ n) =
      (nativeFrame u.frame.native).dilate (n * Real.log 2) := by
  induction n with
  | zero => rw [pow_zero,map_one,Nat.cast_zero,zero_mul,Frame.dilate_zero]
  | succ n ih =>
    rw [pow_succ,map_mul,ih]
    have h : rep R (stretch u).val =
        (nativeFrame u.frame.native).dilate (Real.log 2) := projects (R := R) ((nativeFrame u.frame.native).dilate (Real.log 2))
    rw [h,Frame.dilate_mul,Nat.cast_succ,add_mul,one_mul]

variable (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X)

omit [Fintype ι] [DecidableEq ι] in
theorem axes_stretch (n : ℕ) (x y) :
    (rep R ((stretch u).val ^ n)).val (axes e (x,y)) =
      axes e (((2 : ℂ)^n) • x,((2 : ℂ)^n)⁻¹ • y) := by
  let D := nativeFrame u.frame.native
  rw [stretch_rep,axes_apply,axes_apply]
  change D.scale _ _ = _
  rw [map_add,D.scale_X _ (e x).prop,D.scale_Y _ (D.LX (e y).prop),
    Real.exp_neg,Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  simp only [map_smul,Submodule.coe_smul_of_tower,Complex.ofReal_inv,
    Complex.ofReal_pow,Complex.ofReal_ofNat]

theorem block_stretch (n : ℕ) (g : R.G) :
    top e (g * ((stretch u).val ^ n)⁻¹) = (2:ℂ)^n • top e g ∧
    bottom e (g * ((stretch u).val ^ n)⁻¹) = ((2:ℂ)^n)⁻¹ • bottom e g := by
  have h (x) := pair_apply e (g * ((stretch u).val ^ n)⁻¹) x
  have he (x) : (rep R g⁻¹).val (e x).val =
      axes e ((top e g).toLin' x,(bottom e g).toLin' x) := by
    rw [pair_apply,LinearEquiv.apply_symm_apply]
  have hi (x) := h x
  simp only [mul_inv_rev,inv_inv,map_mul,Subgroup.coe_mul,
    mul_apply_eq_comp,he,axes_stretch,LinearEquiv.symm_apply_apply] at hi
  constructor
  · apply Matrix.toLin'.injective
    rw [map_smul]
    exact LinearMap.ext (fun x ↦ congrArg Prod.fst (hi x))
  apply Matrix.toLin'.injective
  rw [map_smul]
  exact LinearMap.ext (fun x ↦ congrArg Prod.snd (hi x))

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
