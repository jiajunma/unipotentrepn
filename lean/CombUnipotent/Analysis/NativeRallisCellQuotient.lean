import CombUnipotent.Analysis.NativeRallisBlockQuotient

/-! # The quotient in Lemma 7.6 on completed tensors -/

noncomputable section
namespace BMSZ.Analysis.StarExact

variable {E F U V : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V]

/-- The second surjection and separation of the compact pairing identify
the exact left kernel. Openness identifies the two quotient topologies. -/
theorem orbit_quotient (A : Pairing E F) (B : Pairing U V)
    (p : E →L[ℂ] U) (q : F → V)
    (ho : IsOpenMap p) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hB : ∀ u, (∀ v, B u v = 0) → u = 0)
    (h : ∀ z w, A z w = B (p z) (q w)) :
    ∃ e : Star A ≃L[ℂ] U, ∀ z, e (A.ker.mkQ z) = p z := by
  have hk : A.ker = p.ker := by
    ext z
    rw [mem_radical]
    change (∀ w, A z w = 0) ↔ p z = 0
    constructor
    · intro hA
      apply hB
      intro v
      obtain ⟨w,rfl⟩ := hq v
      exact (h z w).symm.trans (hA w)
    · intro hz w
      rw [h,hz,map_zero]
      rfl
  suffices ∀ M : Submodule ℂ E, M = p.ker →
      ∃ e : (E ⧸ M) ≃L[ℂ] U, ∀ z, e (M.mkQ z) = p z from this A.ker hk
  rintro _ rfl
  let e := p.toLinearMap.quotKerEquivOfSurjective hp
  have hc : Continuous e := p.ker.isQuotientMap_mkQ.continuous_iff.mpr p.continuous
  have he : Continuous e.symm := by
    apply (ho.isQuotientMap p.continuous hp).continuous_iff.mpr
    change Continuous (e.symm ∘ e ∘ p.ker.mkQ)
    simp only [Function.comp_def,e.symm_apply_apply]
    exact p.ker.continuous_mkQ
  exact ⟨⟨e,hc,he⟩,fun _ ↦ rfl⟩

end BMSZ.Analysis.StarExact
