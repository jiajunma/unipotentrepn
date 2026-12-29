import CombUnipotent.Annihilator.Coherent
import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Integrality on the actual root lattice -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module LieModule
open scoped Classical

variable {D : LieData} {B : Flag D}

/-- Raise a nonzero adjoint weight vector to the end of its finite
string and apply the primitive-vector theorem for sl₂. -/
theorem LieData.integer (D : LieData) {h e f : D.L} (t : IsSl2Triple h e f)
    (x : D.L) (hx : x ≠ 0) (μ : ℂ) (he : ⁅h,x⁆ = μ • x) :
    ∃ n : ℤ, μ = n := by
  let E := toEnd ℂ D.L D.L e
  let H := toEnd ℂ D.L D.L h
  have stop : ∃ k : ℕ, (E^k) x = 0 := by
    by_contra! hne
    let g : ℕ → ℂ := fun n ↦ μ + 2*n
    have hg : Function.Injective g := by
      intro i j eq
      simpa [g, mul_eq_mul_left_iff] using eq
    apply Set.infinite_range_of_injective hg
    apply H.finite_hasEigenvalue.subset
    rintro _ ⟨i,rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (t.lie_h_pow_toEnd_e he i),hne i⟩)
  obtain ⟨i,hi,hj⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (show (E^0) x ≠ 0 by simpa using hx) stop
  have p : t.HasPrimitiveVectorWith ((E^i) x) (μ + 2 * (i : ℂ)) := by
    refine ⟨hi,t.lie_h_pow_toEnd_e he i,?_⟩
    rw [pow_succ'] at hj
    exact hj
  obtain ⟨m,hm⟩ := p.exists_nat
  refine ⟨(m : ℤ) - 2*i,?_⟩
  push_cast
  exact eq_sub_of_add_eq hm

namespace Flag.Roots
variable (R : B.Roots)

theorem triple (α : R.positive) : ∃ e f : D.L, B.HasRoot α.val e ∧
    B.HasRoot (-α.val) f ∧ IsSl2Triple (R.coroot α.val).val e f := by
  obtain ⟨e,f,he,hf,h⟩ := R.root_pair _ α.prop
  refine ⟨e,f,he,hf,?_,h,?_,?_⟩
  · intro h0
    have hn : R.coroot α.val = 0 := Subtype.ext h0
    have := R.pair _ α.prop
    rw [hn,map_zero] at this
    norm_num at this
  · rw [he.2 _,R.pair _ α.prop,two_smul,two_smul]
  · rw [hf.2 _,LinearMap.neg_apply,R.pair _ α.prop,neg_smul,two_smul,two_smul]

theorem root_integer (α β : R.positive) : R.integral α.val β.val := by
  obtain ⟨e,f,_,_,t⟩ := R.triple β
  obtain ⟨x,_,hx,_,_⟩ := R.root_pair α.val α.prop
  exact D.integer t x hx.1 _ (hx.2 (R.coroot β.val))

theorem lattice_integer : (R.rootLattice : Set B.Weight) ⊆ R.weightGroup := by
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact fun β hβ ↦ R.root_integer ⟨x,hx⟩ ⟨β,hβ⟩
  | zero => exact fun _ _ ↦ ⟨0,by simp⟩
  | add x y _ _ h k =>
    intro β hβ
    obtain ⟨m,hm⟩ := h β hβ
    obtain ⟨n,hn⟩ := k β hβ
    exact ⟨m+n,by rw [LinearMap.add_apply,hm,hn,Int.cast_add]⟩
  | neg x _ h =>
    intro β hβ
    obtain ⟨m,hm⟩ := h β hβ
    exact ⟨-m,by rw [LinearMap.neg_apply,hm,Int.cast_neg]⟩

end Flag.Roots
end BMSZ.Counting.Continuation.AV
