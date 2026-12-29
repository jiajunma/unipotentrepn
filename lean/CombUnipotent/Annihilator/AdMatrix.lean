import CombUnipotent.Annihilator.AdFinite

/-! # Local finiteness for the commutator with a tensor matrix -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module
open scoped Classical

namespace UnderAd
variable {D : LieData} {W : Submodule ℂ D.U} {n : Type} [Fintype n] [DecidableEq n]

/-- Bundle the finite-dimensional subspace of matrices with entries in W. -/
def entries (W : Submodule ℂ D.U) (n : Type) : Submodule ℂ (Matrix n n D.U) where
  carrier := {A | ∀ i j, A i j ∈ W}
  zero_mem' _ _ := W.zero_mem
  add_mem' h k i j := W.add_mem (h i j) (k i j)
  smul_mem' c _ h i j := W.smul_mem c (h i j)

theorem finite_entries (h : UnderAd D W) (n : Type) [Fintype n] :
    (entries (D := D) W n).FG := by
  have : Module.Finite ℂ W := Module.Finite.iff_fg.mpr h.fg
  let f : (n → n → W) →ₗ[ℂ] Matrix n n D.U :=
    { toFun := fun a ↦ Matrix.of (fun i j ↦ (a i j).val)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have e : entries (D := D) W n = LinearMap.range f := by
    refine le_antisymm ?_ ?_
    · intro A ha
      exact ⟨fun i j ↦ ⟨A i j,ha i j⟩,rfl⟩
    rintro _ ⟨a,rfl⟩ i j
    exact (a i j).prop
  rw [e]
  exact Module.Finite.iff_fg.mp inferInstance

theorem bracket (h : UnderAd D W) (X : D.L) (B : Matrix n n D.U)
    (b : n → n → ℂ) (e : ∀ i j, B i j =
      (if i = j then D.gen X else 0) + algebraMap ℂ D.U (b i j))
    (A : Matrix n n D.U) (ha : ∀ i j, A i j ∈ W) (i j : n) :
    (B * A - A * B) i j ∈ W := by
  have hl (k : n) : B i k * A k j =
      (if i = k then D.gen X * A k j else 0) + b i k • A k j := by
    rw [e,add_mul,← Algebra.smul_def]
    split <;> simp
  have hr (k : n) : A i k * B k j =
      (if k = j then A i k * D.gen X else 0) + b k j • A i k := by
    rw [e,mul_add,← Algebra.commutes,← Algebra.smul_def]
    split <;> simp
  simp only [Matrix.sub_apply,Matrix.mul_apply,hl,hr,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [add_sub_add_comm]
  exact W.add_mem (h.stable X _ (ha i j)) (W.sub_mem
    (W.sum_mem fun k _ ↦ W.smul_mem _ (ha k j)) (W.sum_mem fun k _ ↦ W.smul_mem _ (ha i k)))

theorem matrices (Δ : D.U →ₐ[ℂ] Matrix n n D.U)
    (b : D.L → n → n → ℂ) (e : ∀ X i j, Δ (D.gen X) i j =
      (if i = j then D.gen X else 0) + algebraMap ℂ D.U (b X i j))
    (A : Matrix n n D.U) :
    ∃ V : Submodule ℂ (Matrix n n D.U), V.FG ∧ A ∈ V ∧
      ∀ X : D.L, ∀ B ∈ V, Δ (D.gen X) * B - B * Δ (D.gen X) ∈ V := by
  obtain ⟨W,h,hw⟩ := finite_set D (Finset.univ.image fun i : n × n ↦ A i.1 i.2)
  refine ⟨_,h.finite_entries n,?_,fun X B hb ↦ h.bracket X _ (b X) (e X) B hb⟩
  intro i j
  exact hw _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)

end UnderAd

end BMSZ.Counting.Continuation.AV
