import CombUnipotent.Analysis.BalancedVacuumGeometry
import CombUnipotent.Classical.Models

/-!
# Multiplicities of the defining positive operator

The grading exchanges reciprocal eigenspaces. The real structure preserves
each real eigenspace. In quaternionic type the latter supports a
nondegenerate alternating form.
-/

noncomputable section
namespace BMSZ.ClassicalSpace.PositiveDiagonal
open Module
open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {n : ℕ} {a : C.realGroup} (D : PositiveDiagonal a n)

theorem coord_eigen {r : ℝ} {x : V} (hx : a.val x = (r : ℂ) • x)
    (i : Fin n) (hi : D.d i ≠ r) : D.b.coord i x = 0 := by
  have hc : (D.b.coord i).comp a.val.toLinearMap = (D.d i : ℂ) • D.b.coord i := by
    apply D.b.ext
    intro j
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, D.eigen, map_smul, LinearMap.smul_apply]
    by_cases h : i = j
    · rw [h]
    · simp [Basis.coord_apply,h]
  have he := DFunLike.congr_fun hc x
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hx, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at he
  by_contra h
  exact hi (Complex.ofReal_injective (mul_right_cancel₀ h he.symm))

/-- The multiplicity of a real value counts the actual eigenspace,
including repeated diagonal entries. -/
theorem multiplicity (r : ℝ) :
    Fintype.card {i // D.d i = r} =
      finrank ℂ (Module.End.eigenspace a.val.toLinearMap (r : ℂ)) := by
  classical
  let U := Module.End.eigenspace a.val.toLinearMap (r : ℂ)
  let f : U →ₗ[ℂ] ({i // D.d i = r} → ℂ) :=
    LinearMap.pi fun i ↦ (D.b.coord i.val).comp U.subtype
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply D.b.repr.injective
    ext i
    by_cases hi : D.d i = r
    · exact congrFun he ⟨i,hi⟩
    · change D.b.coord i (x : V) = D.b.coord i (y : V)
      rw [D.coord_eigen (Module.End.mem_eigenspace_iff.mp x.property) i hi,
        D.coord_eigen (Module.End.mem_eigenspace_iff.mp y.property) i hi]
  have hsurj : Function.Surjective f := by
    intro y
    let v : {i // D.d i = r} → U := fun i ↦
      ⟨D.b i.val, Module.End.mem_eigenspace_iff.mpr (by
        rw [LinearEquiv.coe_toLinearMap,D.eigen,i.property])⟩
    refine ⟨∑ j, y j • v j, ?_⟩
    ext i
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [map_smul, Pi.smul_apply]
      change y i • D.b.coord i.val (D.b i.val) = _
      simp
    · intro j _ hji
      rw [map_smul, Pi.smul_apply]
      change y j • D.b.coord i.val (D.b j.val) = _
      simp [Basis.coord_apply, show i.val ≠ j.val from fun h ↦ hji (Subtype.ext h.symm)]
    · simp
  have h := (LinearEquiv.ofBijective f ⟨hinj,hsurj⟩).finrank_eq
  rw [Module.finrank_pi] at h
  exact h.symm

variable (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹)
include ha in
theorem reciprocal {r : ℝ} (hr : r ≠ 0) (x : V) (hx : a.val x = (r : ℂ) • x) :
    a.val (C.L x) = ((r⁻¹ : ℝ) : ℂ) • C.L x := by
  rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq] at ha
  have he := congrArg (fun u : C.realGroup ↦ u.val x) ha
  change a.val (C.L (a.val x)) = C.L x at he
  rw [hx, map_smul, map_smul] at he
  rw [Complex.ofReal_inv]
  exact (eq_inv_smul_iff₀ (by exact_mod_cast hr)).mpr he

include ha in
theorem paired (r : ℝ) (hr : r ≠ 0) :
    Fintype.card {i // D.d i = r} = Fintype.card {i // D.d i = r⁻¹} := by
  rw [D.multiplicity,D.multiplicity]
  let U := Module.End.eigenspace a.val.toLinearMap (r : ℂ)
  let W := Module.End.eigenspace a.val.toLinearMap ((r⁻¹ : ℝ) : ℂ)
  let f : U →ₗ[ℂ] W := (C.L.comp U.subtype).codRestrict W fun x ↦
    Module.End.mem_eigenspace_iff.mpr
      (reciprocal ha hr x.val (Module.End.mem_eigenspace_iff.mp x.property))
  suffices Function.Bijective f from (LinearEquiv.ofBijective f this).finrank_eq
  refine ⟨fun x y h ↦ Subtype.ext (C.inverter.val.injective (congrArg Subtype.val h)),?_⟩
  intro y
  have h : C.L y.val ∈ U := by
    apply Module.End.mem_eigenspace_iff.mpr
    simpa only [inv_inv,LinearEquiv.coe_toLinearMap] using
      reciprocal ha (inv_ne_zero hr) y.val (Module.End.mem_eigenspace_iff.mp y.property)
  refine ⟨⟨_, U.smul_mem C.d h⟩, Subtype.ext ?_⟩
  change C.L (C.d • C.L y.val) = y.val
  rw [map_smul, C.L_sq, smul_smul, C.d_sq, one_smul]

theorem quaternionic [FiniteDimensional ℂ V] (h : C.ε * C.d = -1) (r : ℝ) :
    Even (Fintype.card {i // D.d i = r}) := by
  rw [D.multiplicity]
  let U := Module.End.eigenspace a.val.toLinearMap (r : ℂ)
  let B : LinearMap.BilinForm ℂ U := C.B.compl₁₂ (C.L.comp U.subtype) U.subtype
  have hn : B.Nondegenerate := by
    apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro x hx
    have hj : C.J x.val ∈ U := by
      apply Module.End.mem_eigenspace_iff.mpr
      have he : a.val x.val = (r : ℂ) • x.val := Module.End.mem_eigenspace_iff.mp x.property
      rw [LinearEquiv.coe_toLinearMap, ← a.property.2, he, map_smulₛₗ, Complex.conj_ofReal]
    apply Subtype.ext
    change x.val = 0
    by_contra hne
    have hp := C.h_pos hne
    rw [show C.h x.val x.val = 0 from hx ⟨_,hj⟩, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  let b := Module.finBasis ℂ U
  let A := LinearMap.BilinForm.toMatrix b B
  have hdet : A.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hn
  have ht : A.transpose = -A := by
    apply Matrix.ext
    intro i j
    simp only [A, Matrix.transpose_apply, Matrix.neg_apply, LinearMap.BilinForm.toMatrix_apply]
    change C.B (C.L (b j).val) (b i).val = -C.B (C.L (b i).val) (b j).val
    rw [C.L_move, C.B_swap (C.L (b i).val), ← mul_assoc, mul_comm C.d, h, neg_one_mul]
  by_contra ho
  have heq := Matrix.det_transpose A
  rw [ht, Matrix.det_neg, Fintype.card_fin, (Nat.not_even_iff_odd.mp ho).neg_one_pow,
    neg_one_mul] at heq
  exact hdet (by linear_combination -heq / 2)

end BMSZ.ClassicalSpace.PositiveDiagonal
