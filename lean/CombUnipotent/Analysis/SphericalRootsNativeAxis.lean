import CombUnipotent.Analysis.SphericalRootsLocal
import CombUnipotent.Analysis.CartanLieFormula

/-! # Reading native split axes in the defining representation -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {m : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
  (H : Seed C R) (hn : M.Native)

def first (i : Fin R.rank) : Fin (Module.finrank ℂ V) :=
  H.spectrum.enum.symm (.inl (i,⟨0,by rcases R.copies_cases with he|he <;> omega⟩,true))

def coord (i : Fin R.rank) : Mat V →ₗ[ℝ] ℂ where
  toFun X := H.D.b.coord (first H i) ((matrices C).symm X (H.D.b (first H i)))
  map_add' := by intros; simp
  map_smul' := by intros; simp

def diag (g : G) : Coord R.rank := fun i ↦ (coord H i (mat M g)).re

theorem diag_read (g : G) (i : Fin R.rank) : diag M H g i =
    (H.D.b.coord (first H i) (op M g (H.D.b (first H i)))).re := by
  change (H.D.b.coord _ ((matrices C).symm (matrices C (op M g)) _)).re = _
  rw [(matrices C).symm_apply_apply]

theorem diag_cont (hn : M.Native) : Continuous (diag M H) :=
  continuous_pi fun i ↦ ((coord H i).continuous_of_finiteDimensional.comp (mat_cont M hn)).re

omit [FiniteDimensional ℂ V] in
theorem scalar (t : Coord R.rank) (i : Fin R.rank) (x : V) :
    H.D.b.coord (first H i) (H.scale t x) =
      (exp (t i) : ℂ) * H.D.b.coord (first H i) x := by
  let f := H.D.b.coord (first H i)
  suffices f.comp (H.scale t) = (exp (t i) : ℂ) • f from DFunLike.congr_fun this x
  apply H.D.b.ext
  intro j
  rw [LinearMap.comp_apply,H.scale_basis,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  by_cases hj : j = first H i
  · subst j
    rw [Seed.weight,first,H.spectrum.enum.apply_symm_apply]
    rfl
  simp [f,Module.Basis.coord_apply,Ne.symm hj]

theorem diag_value (t : Coord R.rank) (i : Fin R.rank) :
    diag M H (H.radial M t) i = exp (t i) := by
  rw [diag_read,Lie.Basis.op_radial,scalar]
  simp [-Complex.ofReal_exp]

theorem diag_inv (g : G) (t : Coord R.rank) :
    diag M H ((H.radial M t)⁻¹*g*H.radial M t) = diag M H g := by
  have he : (H.radial M t)⁻¹ = H.radial M (-t) := by
    apply inv_eq_of_mul_eq_one_right
    apply op_injective M
    rw [map_mul,Lie.Basis.op_radial,Lie.Basis.op_radial,← H.scale_add,add_neg_cancel,
      H.scale_zero,map_one]
  funext i
  rw [diag_read,diag_read,he,map_mul,map_mul,Lie.Basis.op_radial,Lie.Basis.op_radial,
    mul_apply_eq_comp,H.scale_basis,mul_apply_eq_comp,scalar,map_smul,map_smul,smul_eq_mul]
  rw [Pi.neg_apply,Seed.weight,first,H.spectrum.enum.apply_symm_apply,← mul_assoc,
    ← Complex.ofReal_mul,← Real.exp_add]
  simp [Weights.axis,Weights.pm]

def axis (hn : M.Native) : Axis G R where
  a := H.radial M
  cont := H.continuous M hn
  add t s := by rw [Seed.radial,H.axis_additive,map_mul]; rfl
  diag := diag M H
  continuous := diag_cont M H hn
  value := diag_value M H
  invariant := diag_inv M H

def realization (Q : Lie.Basis H m) (hn : M.Native) :
    Realization (axis M H hn) (Q.frame M hn) where
  proj := MonoidHom.id _
  continuous := continuous_id
  local_inj := ⟨Set.univ,Filter.univ_mem,fun _ _ _ _ h ↦ h⟩
  scales := Q.scales M hn

theorem reversal (hn : M.Native) (s : ℝ) :
    (axis M H hn).a (s • height R) * M.L =
      (M.L : G) * (axis M H hn).a (-(s • height R)) := by
  rw [Axis.neg]
  apply M.rep.injective
  simp only [axis,Seed.radial,map_mul,map_inv,M.rep_L,M.rep.apply_symm_apply]
  have h' := H.axis_inv (s • height R)
  rw [eq_comm,← mul_inv_eq_iff_eq_mul]
  simpa only [mul_inv_rev,inv_inv,mul_assoc] using (congrArg Inv.inv h')

end BMSZ.Analysis.Positive.ClassicalRoots.Native
