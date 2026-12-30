import CombUnipotent.Theory.JAMSMonomialAction
import CombUnipotent.Theory.JAMSBlockCasimir
import CombUnipotent.Theory.JAMSQuadraticAction

/-! # Ordered minors in the original matrix coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ BMSZ.Theory BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Quadratic
open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem minor_disjoint_columns {ι A : Type} [DecidableEq ι] [Ring A] [Algebra ℂ A] {T : ι → ι → A}
    (h : Minors T) (i j k l : ι) (hj : j ≠ k) (hl : l ≠ k) :
    T i j * T k l = T i l * T k j := by
  apply sub_eq_zero.mp
  rw [h i j k l, if_neg hj, if_neg hl, sub_self]

theorem minor_image_iff {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {d : Family.linear.U n
    →ₐ[ℂ] Module.End ℂ V} (i j k l : Fin n) :
    let T := unshift (fun i j ↦ d (generator i j)); d (minorRelation i j k l) = 0 ↔ T i j * T k
      l - T i l * T k j = (if j = k then T i l else 0) - (if l = k then T i j else 0) := by
  have hu (p q : Fin n) : d (unshiftedGenerator p q) =
      unshift (fun a b ↦ d (generator a b)) p q := by
    unfold unshiftedGenerator unshift
    rw [map_sub]
    split_ifs <;> simp only [map_smul, map_one, map_zero]
  dsimp only
  rw [minorRelation, map_sub, map_sub, map_mul, map_mul, map_sub, sub_eq_zero]
  split_ifs <;> simp only [map_zero, hu] <;> exact Iff.rfl

theorem minor_opposite_commutator {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {d :
    Family.linear.U n →ₐ[ℂ] Module.End ℂ V} (i j : Fin n) :
    d (generator i j) * d (generator j i) - d (generator j i) * d (generator i j) = d (generator
      i i) - d (generator j j) := by
  simpa using Highest.generator_relations d i j j i

theorem minor_reverse_product {ι A : Type} [DecidableEq ι] [Ring A] [Algebra ℂ A] {E : ι → ι → A}
    (h : Minors (unshift E)) {i j : ι} (hij : i ≠ j) :
    E i j * E j i = (E i i - (1 / 2 : ℂ) • (1 : A)) * (E j j + (1 / 2 : ℂ) • (1 : A)) := by
  have hh : E j j + (1 / 2 : ℂ) • (1 : A) = unshift E j j + 1 := by
    rw [unshift, if_pos rfl]
    module
  have hii : unshift E i i = E i i - (1 / 2 : ℂ) • (1 : A) := by
    rw [unshift, if_pos rfl]
  calc
    E i j * E j i = unshift E i i * unshift E j j + unshift E i i := by
      rw [reversed_minor h, if_neg hij, add_zero]
    _ = unshift E i i * (unshift E j j + 1) := by
      rw [mul_add, mul_one]
    _ = (E i i - (1 / 2 : ℂ) • (1 : A)) * (unshift E j j + 1) := by
      rw [hii]
    _ = (E i i - (1 / 2 : ℂ) • (1 : A)) * (E j j + (1 / 2 : ℂ) • (1 : A)) := by
      rw [← hh]

theorem minor_root_commutator {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {d : Family.linear.U
    n →ₐ[ℂ] Module.End ℂ V} {i j : Fin n} (hij : i ≠ j) (x : V) :
    d (generator i i) (d (generator i j) x) - d (generator i j) (d (generator i i) x) = d
      (generator i j) x := by
  have hh := Highest.generator_relations d i i i j
  rw [if_pos rfl, if_neg hij.symm, sub_zero] at hh
  simpa only [LinearMap.sub_apply, Module.End.mul_apply] using
    congrArg (fun A : Module.End ℂ V ↦ A x) hh

theorem minor_row_product {ι A : Type} [DecidableEq ι] [Ring A] [Algebra ℂ A] {T : ι → ι → A} (h :
    Minors T) (i j l : ι) (hl : l ≠ j) :
    T i j * T j l = T i l * (T j j + 1) := by
  have ht := h i j j l
  rw [if_pos rfl, if_neg hl, sub_zero] at ht
  rw [mul_add, mul_one, add_comm]
  exact sub_eq_iff_eq_add.mp ht

theorem minor_shifted_trace {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {d : Family.linear.U n
    →ₐ[ℂ] Module.End ℂ V} (h : ∑ i, d (generator i i) = 0) :
    (∑ i, unshift (fun i j ↦ d (generator i j)) i i) = (-(n : ℂ) / 2) • (1 : Module.End ℂ V) := by
  simpa only [unshift, if_true, Fintype.card_fin] using
    (shifted_trace_sum (fun i : Fin n ↦ d (generator i i)) h)

theorem minor_trace_casimir {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A] {E : Fin n → Fin n → A} (hm :
    Minors (unshift E)) (ht : ∑ i, E i i = 0) :
    (∑ i, ∑ j, E i j * E j i) = -((n : ℂ) * ((n : ℂ) - 1) / 4) • (1 : A) := by
  have hb := block_casimir hm (id : Fin n → Fin n) Function.injective_id
  simpa only [id_eq, blockSum, ht, zero_mul, zero_sub, neg_smul, Fintype.card_fin] using hb

theorem minor_vectors_iff {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {d : Family.linear.U n
    →ₐ[ℂ] Module.End ℂ V} (i j k l : Fin n) :
    let T := unshift (fun i j ↦ d (generator i j)); T i j * T k l - T i l * T k j = (if j = k
      then T i l else 0) - (if l = k then T i j else 0) ↔ ∀ x : V, T i j (T k l x) - T i l (T k
      j x) = (if j = k then T i l x else 0) - (if l = k then T i j x else 0) := by
  dsimp only
  constructor
  · intro h x
    have hx := congrArg (fun A : Module.End ℂ V ↦ A x) h
    split_ifs at hx ⊢ <;>
      simpa [LinearMap.sub_apply, Module.End.mul_apply] using hx
  · intro h
    ext x
    have hx := h x
    split_ifs at hx ⊢ <;>
      simpa [LinearMap.sub_apply, Module.End.mul_apply] using hx

theorem minors_push {ι A : Type} [DecidableEq ι] [Ring A] [Algebra ℂ A] {T : ι → ι → A} (h : Minors
    T) {B : Type} [Ring B] (φ : A →+* B) :
    Minors (fun i j ↦ φ (T i j)) := by
  intro i j k l
  have h0 := congrArg φ (h i j k l)
  rw [map_sub, map_sub, map_mul, map_mul] at h0
  split_ifs at h0 ⊢ <;> simpa only [map_zero] using h0

theorem minors_reindex {ι A : Type} [DecidableEq ι] [Ring A] [Algebra ℂ A] {T : ι → ι → A} (h :
    Minors T) {κ : Type} [DecidableEq κ] (a : κ → ι) (ha : Function.Injective a) :
    Minors (fun i j ↦ T (a i) (a j)) := by
  intro i j k l
  simpa only [ha.eq_iff] using h (a i) (a j) (a k) (a l)

theorem unshifted_image {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {d : Family.linear.U n
    →ₐ[ℂ] Module.End ℂ V} (i j : Fin n) :
    d (unshiftedGenerator i j) = unshift (fun i j ↦ d (generator i j)) i j := by
  unfold unshiftedGenerator unshift
  rw [map_sub]
  split_ifs <;> simp only [map_smul, map_one, map_zero]

theorem normal_product {ι A : Type} [DecidableEq ι] [Ring A] [Algebra ℂ A] {T : ι → ι → A} (h :
    Minors T) (i j k l : ι) :
    T i j * T k l - (if j = k then T i l else 0) = T i l * T k j - (if l = k then T i j else 0)
      := by
  have e := sub_eq_iff_eq_add.mp (h i j k l)
  rw [e]
  abel

end BMSZ.Theory.Paper.JAMS.Minimal
