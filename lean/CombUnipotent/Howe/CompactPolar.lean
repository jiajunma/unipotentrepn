import CombUnipotent.Howe.MatrixSpectrum

/-!
# Polar factorization inside the real compact matrix algebra

For an invertible matrix the positive square root of its Gram operator
has the same Hermitian products. The resulting isometry is in the full
compact group. A fourth root gives the factor required by the Fischer
test. All three matrices commute with J and L.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {T a : End ℂ V}

namespace MatrixSpectrum
variable (s : C.MatrixSpectrum T)

theorem calcOp_mul (f g : ℝ → ℝ) :
    s.calcOp f * s.calcOp g = s.calcOp (fun t ↦ f t * g t) := by
  refine s.b.ext fun i ↦ ?_
  rw [mul_apply_eq_comp, s.calcOp_apply, s.calcOp_apply, map_smul,
    s.calcOp_apply, smul_smul, Complex.ofReal_mul, mul_comm]

theorem sqrt_square : s.calcOp Real.sqrt * s.calcOp Real.sqrt = T := by
  rw [s.calcOp_mul]
  refine s.b.ext fun i ↦ ?_
  rw [s.calcOp_apply, s.eigen, Real.mul_self_sqrt (s.pos i).le]

theorem fourth_square :
    s.calcOp (Real.sqrt ∘ Real.sqrt) * s.calcOp (Real.sqrt ∘ Real.sqrt) =
      s.calcOp Real.sqrt := by
  rw [s.calcOp_mul]
  refine s.b.ext fun i ↦ ?_
  rw [s.calcOp_apply, s.calcOp_apply, Function.comp_apply,
    Real.mul_self_sqrt (Real.sqrt_nonneg _)]

theorem calcOp_adjoint [FiniteDimensional ℂ V] (f : ℝ → ℝ) :
    C.bilAdjoint C (s.calcOp f) = s.calcOp f := by
  ext y
  refine C.J_injective (C.form_ext_right fun z ↦ ?_)
  obtain ⟨x, rfl⟩ := C.L_surj z
  exact (compact_adjoint_h (s.calcOp_mem f) x y).symm.trans (s.calcOp_symmetric f x y)

end MatrixSpectrum

variable [FiniteDimensional ℂ V]

theorem MatrixSpectrum.polar (s : C.MatrixSpectrum (C.bilAdjoint C a * a))
    (ha : a ∈ C.compactMatrices) (hi : Function.Injective a) :
    ∃ k : C.compactGroup, a = k.val.toLinearMap * s.calcOp Real.sqrt := by
  let p := s.calcOp Real.sqrt
  have e (x y : V) : C.h (p x) (p y) = C.h (a x) (a y) := by
    rw [s.calcOp_symmetric Real.sqrt x (p y)]
    change C.h x ((p * p) y) = _
    rw [show p * p = _ from s.sqrt_square, compact_gram ha]
  have hinj : Function.Injective p := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply hi
    rw [map_zero]
    by_contra hn
    have hp := C.h_pos hn
    rw [← e, hx] at hp
    simp [h] at hp
  let b := LinearEquiv.ofBijective p ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  let c := LinearEquiv.ofBijective a ⟨hi, LinearMap.surjective_of_injective hi⟩
  let u := b.symm.trans c
  have hu (x : V) : u (p x) = a x := congrArg c (b.symm_apply_apply x)
  have hk : u ∈ C.compactGroup := by
    refine (C.compact_unitary_iff u).mpr ⟨compactMatrices_mul ha
      (compactMatrices_inv (e := b) (s.calcOp_mem Real.sqrt)), ?_⟩
    intro x y
    obtain ⟨v, rfl⟩ := (LinearMap.surjective_of_injective hinj) x
    obtain ⟨w, rfl⟩ := (LinearMap.surjective_of_injective hinj) y
    rw [hu, hu, e]
  exact ⟨⟨u, hk⟩, LinearMap.ext fun x ↦ (hu x).symm⟩

theorem compact_polar_factor (ha : a ∈ C.compactMatrices) (hi : Function.Injective a) :
    ∃ (k : C.compactGroup) (r : End ℂ V), r ∈ C.compactMatrices ∧
      a = k.val.toLinearMap * (C.bilAdjoint C r * r) := by
  obtain ⟨s⟩ := gram_spectrum ha hi
  obtain ⟨k, hk⟩ := s.polar ha hi
  refine ⟨k, _, s.calcOp_mem (Real.sqrt ∘ Real.sqrt), ?_⟩
  rw [s.calcOp_adjoint, s.fourth_square, ← hk]

end BMSZ.ClassicalSpace
