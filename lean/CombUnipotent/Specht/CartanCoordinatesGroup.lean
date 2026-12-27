import CombUnipotent.Specht.CartanCoordinatesNormalizer
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The centralizer and the normalizer quotient in the matrix group

Work in the units of the full matrix algebra. A normalizing matrix acts by
pullback on the diagonal multipliers. Since vectors act on the right,
the homomorphism to the real Weyl group uses the inverse support permutation.
-/

noncomputable section
namespace BMSZ.Counting.Wreath.TypeD.Lines
open Equiv Finset SignedPerm Paired Roots
open scoped Classical ComplexConjugate

variable {t s r : ℕ} {K : Type}

abbrev Mat (t s r : ℕ) (K : Type) := Matrix (LinesOf t s r K) (LinesOf t s r K) ℂ

variable [DecidableEq K] [Fintype K]

/-- Centralization in the matrix algebra, prior to imposing any form conditions. -/
def Centralizes (A : Mat t s r K) : Prop :=
  ∀ z, Torus z → A * Matrix.diagonal z = Matrix.diagonal z * A

theorem centralizes_iff (A : Mat t s r K) :
    Centralizes A ↔ ∃ z, A = Matrix.diagonal z := by
  constructor
  · intro h
    refine ⟨fun i ↦ A i i,?_⟩
    ext i j
    rw [Matrix.diagonal_apply]
    split
    · next hij => subst j; rfl
    · next hij =>
      by_contra hn
      have he := congrArg (fun M : Mat t s r K ↦ M i j) (h _ (probe_torus i))
      rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (probe i i)] at he
      exact probe_separates hij (mul_left_cancel₀ hn he.symm)
  · rintro ⟨z,rfl⟩ w _
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_apply]
    split
    · next hij => subst j; exact mul_comm _ _
    · simp

theorem centralizer (A : Mat t s r K) :
    SpecialReal A ∧ Centralizes A ↔ ∃ z, Torus z ∧ A = Matrix.diagonal z := by
  rw [centralizes_iff]
  constructor
  · rintro ⟨h,z,rfl⟩
    exact ⟨z,(torus_iff _).mpr h,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(torus_iff _).mp hz,z,rfl⟩

def weight (t s r : ℕ) (K : Type) [Fintype K] :
    realWeyl t s r K →* Perm (LinesOf t s r K) :=
  onLines.comp ((normalMap t s r K).comp (realWeyl t s r K).subtype)

omit [DecidableEq K] in
theorem weight_injective : Function.Injective (weight t s r K) :=
  fun _ _ h ↦ Subtype.ext (normalMap_injective (onLines_injective h))

variable {A B : Mat t s r K} {u v : realWeyl t s r K}

/-- A normalizing matrix with prescribed row support. -/
def HasSupport (A : Mat t s r K) (u : realWeyl t s r K) : Prop :=
  ∃ z, Torus z ∧ A = matrix (weight t s r K u) z

theorem HasSupport.unique (ha : HasSupport A u) (hb : HasSupport A v) : u = v := by
  obtain ⟨z,hz,he⟩ := ha
  obtain ⟨w,_,hf⟩ := hb
  exact weight_injective (matrix_unique hz.1 (he.symm.trans hf)).1

theorem hasSupport_iff (A : Mat t s r K) :
    SpecialReal A ∧ Normalizes A ↔ ∃ u, HasSupport A u := by
  rw [matrix_normalizer]
  constructor
  · rintro ⟨⟨u,z⟩,he,_⟩
    exact ⟨u,z.val,z.prop,he⟩
  · rintro ⟨u,z,hz,he⟩
    refine ⟨(u,⟨z,hz⟩),he,?_⟩
    rintro ⟨v,w⟩ hv
    have hh := matrix_unique hz.1 (he.symm.trans hv)
    exact Prod.ext (Subtype.ext (normalMap_injective (onLines_injective hh.1.symm)))
      (Subtype.ext hh.2.symm)

omit [DecidableEq K] in
theorem weight_pullback (u : realWeyl t s r K) {z : LinesOf t s r K → ℂ}
    (hz : Torus z) : Torus (z ∘ weight t s r K u) :=
  pullback (onLines_paired _) ((realLines_iff _).mpr ⟨u.val,rfl⟩).1 hz

omit [DecidableEq K] [Fintype K] in
private theorem torus_one : Torus (fun _ : LinesOf t s r K ↦ (1 : ℂ)) :=
  ⟨fun _ ↦ one_mul _,fun _ ↦ (map_one _).symm⟩

omit [DecidableEq K] [Fintype K] in
private theorem torus_mul {z w : LinesOf t s r K → ℂ} (hz : Torus z) (hw : Torus w) :
    Torus (fun i ↦ z i * w i) :=
  ⟨fun x ↦ by rw [mul_mul_mul_comm,hz.1 x,hw.1 x,mul_one],
   fun x ↦ by simp only [hz.2 x,hw.2 x,map_mul]⟩

omit [DecidableEq K] [Fintype K] in
private theorem torus_inv {z : LinesOf t s r K → ℂ} (hz : Torus z) :
    Torus (fun i ↦ (z i)⁻¹) :=
  ⟨fun x ↦ by rw [← mul_inv,hz.1 x,inv_one],fun x ↦ by simp only [hz.2 x,map_inv₀]⟩

private theorem matrix_one (t s r : ℕ) (K : Type) [DecidableEq K] [Fintype K] :
    matrix (1 : Perm (LinesOf t s r K)) (fun _ ↦ 1) = 1 := by
  ext i j
  rw [matrix_apply,Matrix.one_apply]
  rfl

theorem matrix_mul (u v : realWeyl t s r K) (z w : LinesOf t s r K → ℂ) :
    matrix (weight t s r K u) z * matrix (weight t s r K v) w =
      matrix (weight t s r K (v * u)) (fun i ↦ z i * w (weight t s r K u i)) := by
  ext i j
  simp only [Matrix.mul_apply,matrix_apply,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  simp only [map_mul,Perm.mul_apply,mul_ite,mul_zero]

theorem HasSupport.mul (ha : HasSupport A u) (hb : HasSupport B v) :
    HasSupport (A * B) (v * u) := by
  obtain ⟨z,hz,rfl⟩ := ha
  obtain ⟨w,hw,rfl⟩ := hb
  exact ⟨_,torus_mul hz (weight_pullback u hw),matrix_mul u v z w⟩

theorem HasSupport.inv {a : (Mat t s r K)ˣ} (ha : HasSupport a.val u) :
    HasSupport a.inv u⁻¹ := by
  obtain ⟨z,hz,he⟩ := ha
  refine ⟨_,weight_pullback u⁻¹ (torus_inv hz),?_⟩
  suffices a.val * matrix (weight t s r K u⁻¹) ((fun i ↦ (z i)⁻¹) ∘ weight t s r K u⁻¹) =
      1 by
    simpa [← mul_assoc,a.inv_val] using congrArg (fun M ↦ a.inv * M) this.symm
  have hn (i : LinesOf t s r K) : z i ≠ 0 :=
    fun h ↦ (show (0 : ℂ) ≠ 1 from zero_ne_one) (by simpa [h] using hz.1 i)
  rw [he,matrix_mul,inv_mul_cancel,map_one]
  simpa [hn] using matrix_one t s r K

/-- The real determinant-one matrix normalizer, as a subgroup of the general linear group. -/
def matrixGroup (t s r : ℕ) (K : Type) [DecidableEq K] [Fintype K] :
    Subgroup (Mat t s r K)ˣ where
  carrier := {a | SpecialReal a.val ∧ Normalizes a.val}
  one_mem' := by
    apply (hasSupport_iff _).mpr
    refine ⟨1,_,torus_one,?_⟩
    rw [map_one,matrix_one]
    rfl
  mul_mem' := by
    intro a b ha hb
    obtain ⟨u,hu⟩ := (hasSupport_iff a.val).mp ha
    obtain ⟨v,hv⟩ := (hasSupport_iff b.val).mp hb
    exact (hasSupport_iff (a.val * b.val)).mpr ⟨_,hu.mul hv⟩
  inv_mem' := by
    intro a ha
    obtain ⟨u,hu⟩ := (hasSupport_iff a.val).mp ha
    exact (hasSupport_iff a.inv).mpr ⟨_,hu.inv⟩

end BMSZ.Counting.Wreath.TypeD.Lines
