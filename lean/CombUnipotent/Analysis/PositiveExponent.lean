import CombUnipotent.Analysis.CartanLieFormula

/-! # The quadratic trace on the entire noncompact tangent space -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature}
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)

namespace Noncompact

variable (X : noncompact C)

omit [FiniteDimensional ℂ V] in
theorem anti (x : V) : C.L (X.val x) = (-X.val) (C.L x) := by
  rw [← C.theta_L,show C.theta X.val = -X.val from X.property.2]

omit [FiniteDimensional ℂ V] in
theorem symmetric (x y : V) : C.h (X.val x) y = C.h x (X.val y) := by
  unfold ClassicalSpace.h
  rw [anti,LinearMap.neg_apply,map_neg,LinearMap.neg_apply,X.property.1.2 y]
  exact neg_eq_of_add_eq_zero_right (X.property.1.1 _ _)

def element : C.realGroup :=
  ⟨exEquiv (matrices C) X.val,ex_real (matrices C) X.property.1⟩

theorem inverse :
    C.inverter * element X * C.inverter⁻¹ = (element X)⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
  change C.L (ex (matrices C) X.val x) = ex (matrices C) (-X.val) (C.L x)
  refine compare (matrices C) ((C.L.restrictScalars ℝ).comp (ev x))
    (ev (C.L x)) X.val (-X.val) ?_
  intro n
  change C.L ((X.val^n) x) = ((-X.val)^n) (C.L x)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,anti,ih,mul_apply_eq_comp]

theorem diagonal :
    ∃ (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
      (d : Fin (Module.finrank ℂ V) → ℝ),
      ∀ i, X.val (b i) = (d i : ℂ) • b i := by
  let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
  have hs : X.val.IsSymmetric := fun x y ↦ (symmetric X y x).symm
  exact ⟨(hs.eigenvectorBasis rfl).toBasis,hs.eigenvalues rfl,hs.apply_eigenvectorBasis rfl⟩

omit [FiniteDimensional ℂ V] in
theorem trace_eigen {b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V}
    {d : Fin (Module.finrank ℂ V) → ℝ}
    (he : ∀ i, X.val (b i) = (d i : ℂ) • b i) :
    (LinearMap.trace ℂ V (X.val * X.val)).re = ∑ i, (d i)^2 := by
  have hh (i) : (X.val * X.val) (b i) = ((d i ^ 2 : ℝ) : ℂ) • b i := by
    rw [mul_apply_eq_comp,he,map_smul,he,smul_smul,sq,Complex.ofReal_mul]
  have ht : LinearMap.trace ℂ V (X.val * X.val) = ∑ i, ((d i ^ 2 : ℝ) : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [LinearMap.toMatrix_apply,hh]
  rw [ht,← Complex.ofReal_sum,Complex.ofReal_re]

def exponential : G := M.rep.symm (element X)

theorem trace (hf : R.Fits C) :
    (LinearMap.trace ℂ V (X.val * X.val)).re =
      (2 * R.copies : ℝ) * ∑ i, (M.coord R hf (exponential M X) i)^2 := by
  obtain ⟨b,d,he⟩ := diagonal X
  let D : PositiveDiagonal (element X) (Module.finrank ℂ V) :=
    ⟨b,fun i ↦ Real.exp (d i),fun i ↦ Real.exp_pos _,
      fun i ↦ ex_scalar (matrices C) X.val (b i) (d i) (he i)⟩
  obtain ⟨t,ho,hp,⟨s⟩⟩ := D.ordered (inverse X) R hf
  have ht : M.Singular R (exponential M X) t := by
    refine ⟨_,D,?_,⟨s⟩⟩
    rw [exponential,M.rep.apply_symm_apply]
    simpa only [one_mul] using (polarGram_of_compact (k := 1)
      C.compactGroup.one_mem (inverse X)).symm
  have hw (i) : d i = Weights.axis t (s.enum i) := Real.exp_injective (s.value i)
  rw [← ht.ordered_eq ho hp hf,trace_eigen X he]
  calc
    _ = ∑ i, Weights.axis t (s.enum i) ^ 2 := by simp_rw [hw]
    _ = ∑ i, Weights.axis t i ^ 2 := Equiv.sum_comp s.enum (fun i ↦ Weights.axis t i ^ 2)
    _ = _ := by
      rw [Weights.sum_axes R.copies R.zeroWeights t (fun x ↦ x^2)]
      simp only [neg_sq,← two_mul,← Finset.mul_sum]
      ring

theorem axis (H : Seed C R) (t : Coord R.rank) :
    exponential M ⟨gen H t,gen_real H t,gen_theta H t⟩ = H.radial M t := by
  apply M.rep.injective
  rw [exponential,M.rep.apply_symm_apply,Seed.radial,M.rep.apply_symm_apply]
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply H.D.b.ext
  intro i
  change ex (matrices C) (gen H t) (H.D.b i) = H.scale t (H.D.b i)
  rw [ex_scalar (matrices C) _ _ _ (gen_basis H t i),H.scale_basis]
  rfl

end Noncompact
end BMSZ.Analysis.Polar.Lie
