import CombUnipotent.Homogeneous.FixedVectors

/-! # Spanning a system of equations by its rational solutions -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

variable {P : Submodule L (ι → L)} {v : ι → L}

/-- No averaging over an infinite Galois group is needed. -/
theorem rational_elimination (s : Finset ι) (hv : v ∈ conjugateCore K P)
    (hs : ∀ i ∉ s, v i = 0) (W : Submodule L (ι → L))
    (hW : ∀ w ∈ P, (∀ i, ∃ c : K, algebraMap K L c = w i) → w ∈ W) :
    v ∈ W := by
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    by_cases he : v = 0
    · rw [he]; exact W.zero_mem
    obtain ⟨w,hw,hn,hs',hf⟩ := rational_vector s hv he hs
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    change w i ≠ 0 at hi
    have him : i ∈ s := by by_contra h;exact hi (hs' i h)
    let c := v i / w i
    have hr : v - c • w ∈ W :=
      ih (s.erase i) (Finset.erase_ssubset him)
        ((conjugateCore K P).sub_mem hv ((conjugateCore K P).smul_mem c hw)) (by
          intro j hj
          by_cases e : j = i
          · rw [e,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hi,sub_self]
          have h : j ∉ s := fun h ↦ hj (Finset.mem_erase.mpr ⟨e,h⟩)
          simp [hs j h,hs' j h])
    simpa only [sub_add_cancel] using W.add_mem hr (W.smul_mem c (hW _ (core_le K _ hw) hf))

theorem rational_span [Finite ι] (hv : v ∈ conjugateCore K P) :
    v ∈ Submodule.span L {w | w ∈ P ∧ ∀ i, ∃ c : K, algebraMap K L c = w i} := by
  let _ := Fintype.ofFinite ι
  exact rational_elimination Finset.univ hv (by simp) _
    (fun w hw hf ↦ Submodule.subset_span ⟨hw,hf⟩)

/-- To test a linear condition on every conjugate solution it suffices to test
rational solutions of the original equations. -/
theorem rational_test [Finite ι] (hv : v ∈ conjugateCore K P) (W : Submodule L (ι → L))
    (hW : ∀ c : ι → K, (fun i ↦ algebraMap K L (c i)) ∈ P →
      (fun i ↦ algebraMap K L (c i)) ∈ W) : v ∈ W := by
  refine (Submodule.span_le.mpr ?_ : Submodule.span L _ ≤ W) (rational_span hv)
  rintro w ⟨hw,hf⟩
  choose c hc using hf
  exact (funext hc) ▸ hW c (by rwa [funext hc])

end BMSZ.Homogeneous
