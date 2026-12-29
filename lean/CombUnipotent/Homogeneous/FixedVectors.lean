import Mathlib.FieldTheory.Galois.Infinite

/-! # Finding rational vectors by eliminating one coordinate -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

variable (K)

/-- The part of a linear system satisfying every conjugate equation. -/
def conjugateCore (P : Submodule L (ι → L)) : Submodule L (ι → L) where
  carrier := {v | ∀ σ : L ≃ₐ[K] L, (fun i ↦ σ (v i)) ∈ P}
  zero_mem' := by intro σ; simp; exact P.zero_mem
  add_mem' := by
    intro x y hx hy σ
    simp only [Pi.add_apply,map_add]
    exact P.add_mem (hx σ) (hy σ)
  smul_mem' := by
    intro a x hx σ
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
    exact P.smul_mem (σ a) (hx σ)

omit [IsGalois K L] in
theorem core_le (P : Submodule L (ι → L)) : conjugateCore K P ≤ P :=
  fun _ hv ↦ hv (AlgEquiv.refl)

omit [IsGalois K L] in
theorem core_stable {P : Submodule L (ι → L)} {v : ι → L} (hv : v ∈ conjugateCore K P)
    (σ : L ≃ₐ[K] L) : (fun i ↦ σ (v i)) ∈ conjugateCore K P :=
  fun τ ↦ hv (σ.trans τ)

theorem fixed_scalar (x : L) (hx : ∀ σ : L ≃ₐ[K] L, σ x = x) :
    ∃ c : K, algebraMap K L c = x :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx

variable {K} {P : Submodule L (ι → L)}

/-- A nonzero vector in the core yields a fixed vector with no larger support. -/
theorem rational_vector (s : Finset ι) {v : ι → L} (hv : v ∈ conjugateCore K P)
    (hz : v ≠ 0) (hs : ∀ i ∉ s, v i = 0) :
    ∃ w ∈ conjugateCore K P, w ≠ 0 ∧ (∀ i ∉ s, w i = 0) ∧
      ∀ i, ∃ c : K, algebraMap K L c = w i := by
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    change v i ≠ 0 at hi
    have him : i ∈ s := by by_contra h; exact hi (hs i h)
    let u := (v i)⁻¹ • v
    have hu : u ∈ conjugateCore K P := (conjugateCore K P).smul_mem _ hv
    have hi' : u i = 1 := inv_mul_cancel₀ hi
    have hs' (j) (hj : j ∉ s) : u j = 0 := by simp [u,hs j hj]
    by_cases h : ∀ σ : L ≃ₐ[K] L, (fun j ↦ σ (u j)) = u
    · refine ⟨u,hu,?_,hs',fun j ↦ fixed_scalar K _ (fun σ ↦ congrFun (h σ) j)⟩
      intro he
      simp [he] at hi'
    push Not at h
    obtain ⟨σ,hσ⟩ := h
    obtain ⟨w,hw,hn,hw',hd⟩ := ih (s.erase i) (Finset.erase_ssubset him)
      ((conjugateCore K P).sub_mem (core_stable K hu σ) hu) (sub_ne_zero.mpr hσ) (by
        intro j hj
        by_cases e : j = i
        · simp [e,hi']
        have h : j ∉ s := fun h ↦ hj (Finset.mem_erase.mpr ⟨e,h⟩)
        simp [hs' j h])
    exact ⟨w,hw,hn,fun j hj ↦ hw' _ (fun e ↦ hj (Finset.mem_erase.mp e).2),hd⟩

end BMSZ.Homogeneous
