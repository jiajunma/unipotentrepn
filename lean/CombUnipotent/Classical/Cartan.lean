import CombUnipotent.Classical.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Real forms and the infinitesimal Cartan decomposition

The conjugation on endomorphisms is an involution even for quaternionic spaces.
The two Cartan projections preserve the real form. The complex minus space is
the space used by the moment maps, while its real points are self-adjoint.
-/

noncomputable section
open Complex
open scoped ComplexConjugate
open LinearMap.BilinForm

namespace BMSZ.ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

/-- Commutation with J defines real points, also when J squares to minus one. -/
def IsReal (A : Module.End ℂ V) : Prop := ∀ x, C.J (A x) = A (C.J x)

/-- Conjugation by the antilinear operator J. -/
def sigma (A : Module.End ℂ V) : Module.End ℂ V where
  toFun x := (C.ε * C.d) • C.J (A (C.J x))
  map_add' x y := by simp [smul_add]
  map_smul' a x := by
    simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, star_star]
    exact smul_comm _ _ _

theorem sigma_J (A : Module.End ℂ V) (x : V) :
    C.sigma A (C.J x) = C.J (A x) := by
  have hc : conj (C.ε * C.d) = C.ε * C.d := by
    rcases C.ε_cases with ha | ha <;> rcases C.d_cases with hb | hb <;> simp [ha, hb]
  change (C.ε * C.d) • C.J (A (C.J (C.J x))) = _
  rw [C.J_sq, map_smul, map_smulₛₗ]
  change (C.ε * C.d) • (conj (C.ε * C.d) • C.J (A x)) = _
  rw [hc, smul_smul, mul_mul_mul_comm C.ε C.d C.ε C.d, C.ε_sq, C.d_sq, mul_one, one_smul]

theorem sigma_sq (A : Module.End ℂ V) : C.sigma (C.sigma A) = A := by
  ext x
  obtain ⟨y, rfl⟩ := C.J_surjective x
  obtain ⟨z, rfl⟩ := C.J_surjective y
  rw [C.sigma_J, C.sigma_J, C.J_sq, C.J_sq, map_smul]

theorem sigma_smul (a : ℂ) (A : Module.End ℂ V) :
    C.sigma (a • A) = conj a • C.sigma A := by
  ext x
  obtain ⟨y, rfl⟩ := C.J_surjective x
  rw [C.sigma_J, LinearMap.smul_apply, LinearMap.smul_apply, C.sigma_J, map_smulₛₗ]

theorem sigma_eq_iff (A : Module.End ℂ V) : C.sigma A = A ↔ C.IsReal A := by
  constructor
  · intro h x
    rw [← C.sigma_J, h]
  · intro h
    ext x
    obtain ⟨y, rfl⟩ := C.J_surjective x
    rw [C.sigma_J, h y]

theorem sigma_mem_g {A : Module.End ℂ V} (hA : A ∈ C.g) : C.sigma A ∈ C.g := by
  intro x y
  obtain ⟨x, rfl⟩ := C.J_surjective x
  obtain ⟨y, rfl⟩ := C.J_surjective y
  rw [C.sigma_J, C.sigma_J, C.B_J, C.B_J, ← map_add, hA x y, map_zero]

/-- Complex-linear Cartan involution on endomorphisms. -/
def theta : Module.End ℂ (Module.End ℂ V) where
  toFun A := C.S.comp (A.comp C.S)
  map_add' A D := by ext x; simp
  map_smul' a A := by ext x; simp

theorem theta_apply (A : Module.End ℂ V) (x : V) :
    C.theta A x = C.S (A (C.S x)) := rfl

theorem theta_sq (A : Module.End ℂ V) : C.theta (C.theta A) = A := by
  ext x
  rw [C.theta_apply, C.theta_apply, C.S_sq, C.S_sq]

theorem theta_L (A : Module.End ℂ V) (x : V) : C.theta A (C.L x) = C.L (A x) := by
  rw [C.L_eq_phase_S, map_smul, C.theta_apply, C.S_sq, ← C.L_eq_phase_S]

theorem sigma_theta (A : Module.End ℂ V) : C.sigma (C.theta A) = C.theta (C.sigma A) := by
  ext x
  obtain ⟨y, rfl⟩ := C.J_surjective x
  have hL : ∃ z, C.L z = y := by
    refine ⟨C.d • C.L y, ?_⟩
    rw [map_smul, C.L_sq, smul_smul, C.d_sq, one_smul]
  obtain ⟨z, rfl⟩ := hL
  rw [C.sigma_J, C.theta_L, C.comm, C.comm, C.theta_L, C.sigma_J]

theorem theta_mem_g {A : Module.End ℂ V} (hA : A ∈ C.g) : C.theta A ∈ C.g := by
  intro x y
  have hs (u v : V) : C.B u (C.S v) = C.d * C.B (C.S u) v := by
    simpa only [C.S_sq] using C.B_S (C.S u) v
  rw [C.theta_apply, C.theta_apply, C.S_move, hs x, ← mul_add, hA, mul_zero]

/-- The complexified compact summand. -/
def k : Submodule ℂ (Module.End ℂ V) := C.g ⊓ LinearMap.ker (C.theta - LinearMap.id)

theorem mem_k {A : Module.End ℂ V} : A ∈ C.k ↔ A ∈ C.g ∧ C.theta A = A := by
  rw [k, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]

theorem mem_p {A : Module.End ℂ V} : A ∈ C.p ↔ A ∈ C.g ∧ C.theta A = -A := by
  constructor
  · rintro ⟨hA, ha⟩
    refine ⟨hA, ?_⟩
    ext x
    rw [C.theta_apply, ha, C.S_sq, LinearMap.neg_apply]
  · rintro ⟨hA, ha⟩
    refine ⟨hA, fun x ↦ ?_⟩
    simpa only [C.theta_apply, C.S_sq, LinearMap.neg_apply] using
      DFunLike.congr_fun ha (C.S x)

/-- Half the sum with the Cartan conjugate. -/
def compactPart (A : Module.End ℂ V) : Module.End ℂ V := (2 : ℂ)⁻¹ • (A + C.theta A)

/-- Half the difference from the Cartan conjugate. -/
def noncompactPart (A : Module.End ℂ V) : Module.End ℂ V := (2 : ℂ)⁻¹ • (A - C.theta A)

theorem compactPart_mem {A : Module.End ℂ V} (hA : A ∈ C.g) : C.compactPart A ∈ C.k := by
  refine C.mem_k.mpr ⟨C.g.smul_mem _ (C.g.add_mem hA (C.theta_mem_g hA)), ?_⟩
  rw [compactPart, map_smul, map_add, C.theta_sq, add_comm]

theorem noncompactPart_mem {A : Module.End ℂ V} (hA : A ∈ C.g) :
    C.noncompactPart A ∈ C.p := by
  refine C.mem_p.mpr ⟨C.g.smul_mem _ (C.g.sub_mem hA (C.theta_mem_g hA)), ?_⟩
  rw [noncompactPart, map_smul, map_sub, C.theta_sq, ← smul_neg, neg_sub]

theorem cartan_sum (A : Module.End ℂ V) : C.compactPart A + C.noncompactPart A = A := by
  rw [compactPart, noncompactPart, ← smul_add, add_add_sub_cancel, ← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem cartan_sup : C.k ⊔ C.p = C.g := by
  refine le_antisymm (sup_le (fun _ h ↦ (C.mem_k.mp h).1) (fun _ h ↦ (C.mem_p.mp h).1)) ?_
  intro A hA
  exact Submodule.mem_sup.mpr ⟨_, C.compactPart_mem hA, _, C.noncompactPart_mem hA,
    C.cartan_sum A⟩

theorem cartan_disjoint : Disjoint C.k C.p := by
  refine Submodule.disjoint_def.mpr fun A ha hb ↦ ?_
  have h := (C.mem_k.mp ha).2.symm.trans (C.mem_p.mp hb).2
  have hz : (2 : ℂ) • A = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact h
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem theta_real {A : Module.End ℂ V} (hr : C.IsReal A) : C.IsReal (C.theta A) := by
  rw [← C.sigma_eq_iff, C.sigma_theta, (C.sigma_eq_iff A).mpr hr]

/-- Both projections of a real Lie algebra element are real. -/
theorem cartan_real {A : Module.End ℂ V} (hr : C.IsReal A) :
    C.IsReal (C.compactPart A) ∧ C.IsReal (C.noncompactPart A) := by
  have ht := C.theta_real hr
  constructor <;> intro x <;>
    simp only [compactPart, noncompactPart, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, map_smulₛₗ, map_inv₀, map_ofNat, map_add, map_sub, hr x, ht x]

/-- Real infinitesimal Cartan decomposition with unique summands. -/
theorem real_decomposition {A : Module.End ℂ V} (hA : A ∈ C.g) (hr : C.IsReal A) :
    ∃! z : Module.End ℂ V × Module.End ℂ V,
      z.1 ∈ C.k ∧ C.IsReal z.1 ∧ z.2 ∈ C.p ∧ C.IsReal z.2 ∧ z.1 + z.2 = A := by
  obtain ⟨hk, hp⟩ := C.cartan_real hr
  refine ⟨(C.compactPart A, C.noncompactPart A),
    ⟨C.compactPart_mem hA, hk, C.noncompactPart_mem hA, hp, C.cartan_sum A⟩, ?_⟩
  rintro ⟨X, Y⟩ ⟨hx, _, hy, _, he⟩
  change X + Y = A at he
  have hsub : X - C.compactPart A = C.noncompactPart A - Y := by
    rw [sub_eq_sub_iff_add_eq_add, he, add_comm (C.noncompactPart A), C.cartan_sum]
  have hz : X - C.compactPart A = 0 :=
    Submodule.disjoint_def.mp C.cartan_disjoint _ (C.k.sub_mem hx (C.compactPart_mem hA))
      (by rw [hsub]; exact C.p.sub_mem (C.noncompactPart_mem hA) hy)
  exact Prod.ext (sub_eq_zero.mp hz) (sub_eq_zero.mp (hsub.symm.trans hz)).symm

/-- On the real algebra, minus the Cartan involution gives the h-adjoint. -/
theorem real_adjoint {A : Module.End ℂ V} (hA : A ∈ C.g) (hr : C.IsReal A) (x y : V) :
    C.h (A x) y = -C.h x (C.theta A y) := by
  unfold h
  rw [← C.theta_L, C.theta_real hr y]
  exact eq_neg_of_add_eq_zero_left (C.theta_mem_g hA (C.L x) (C.J y))

theorem compact_skew {A : Module.End ℂ V} (ha : A ∈ C.k) (hr : C.IsReal A) (x y : V) :
    C.h (A x) y = -C.h x (A y) := by
  obtain ⟨hg, hθ⟩ := C.mem_k.mp ha
  rw [C.real_adjoint hg hr, hθ]

theorem noncompact_selfAdjoint {A : Module.End ℂ V} (ha : A ∈ C.p)
    (hr : C.IsReal A) (x y : V) : C.h (A x) y = C.h x (A y) := by
  obtain ⟨hg, hθ⟩ := C.mem_p.mp ha
  rw [C.real_adjoint hg hr, hθ, LinearMap.neg_apply]
  simp [h]

end BMSZ.ClassicalSpace
