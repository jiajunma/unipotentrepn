import CombUnipotent.Theory.WavefrontColumnDetection

/-! # A closed zero condition on tests with a fixed compact support -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G : Type} [TopologicalSpace G] {V : Submodule ℂ (G → ℂ)}
    {T R : V →ₗ[ℂ] ℂ}

theorem OrderZero.sub (hT : OrderZero T) (hR : OrderZero R) : OrderZero (T-R) := by
  intro S hS
  obtain ⟨A,hA,ha⟩ := hT S hS
  obtain ⟨B,hB,hb⟩ := hR S hS
  refine ⟨A+B,add_nonneg hA hB,fun f c hc hs h ↦ ?_⟩
  rw [mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (ha f c hc hs h) (hb f c hc hs h))

def zeroSpace (T : V →ₗ[ℂ] ℂ) (S : Set G) : Submodule ℂ C(S,ℂ) where
  carrier := {x | ∃ f : V, (∀ t ∉ S, f.val t = 0) ∧ (∀ t : S, f.val t = x t) ∧ T f = 0}
  zero_mem' := ⟨0,fun _ _ ↦ rfl,fun _ ↦ rfl,map_zero T⟩
  add_mem' := by
    rintro x y ⟨f,hf,he,ht⟩ ⟨g,hg,hg',ht'⟩
    exact ⟨f+g,fun t h ↦ by simp [hf t h,hg t h],fun t ↦ by simp [he t,hg' t],
      by rw [map_add,ht,ht',add_zero]⟩
  smul_mem' := by
    rintro c x ⟨f,hf,he,ht⟩
    exact ⟨c • f,fun t h ↦ by simp [hf t h],fun t ↦ by simp [he t],by rw [map_smul,ht,smul_zero]⟩

theorem OrderZero.closure (hT : OrderZero T) (S : Set G) (hS : IsCompact S)
    (f : V) (hs : ∀ t ∉ S, f.val t = 0) (x : C(S,ℂ))
    (he : ∀ t : S, f.val t = x t) (h : x ∈ (zeroSpace T S).topologicalClosure) :
    T f = 0 := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨B,_,hb⟩ := hT S hS
  have hc : IsClosed {z : C(S,ℂ) | ‖T f‖ ≤ ‖x-z‖ * B} :=
    isClosed_le continuous_const ((continuous_const.sub continuous_id).norm.mul continuous_const)
  have hz : (zeroSpace T S : Set C(S,ℂ)) ⊆ {z | ‖T f‖ ≤ ‖x-z‖ * B} := by
    rintro z ⟨g,hg,hg',ht⟩
    have hs' (t : G) (h : t ∉ S) : (f-g).val t = 0 := by simp [hs t h,hg t h]
    have hm : Function.support (f-g).val ⊆ S :=
      fun t hn ↦ by by_contra h; exact hn (hs' t h)
    have hd (t : G) : ‖(f-g).val t‖ ≤ ‖x-z‖ := by
      by_cases h : t ∈ S
      · have e : (f-g).val t = (x-z) ⟨t,h⟩ := congrArg₂ (· - ·) (he ⟨t,h⟩) (hg' ⟨t,h⟩)
        rw [e]
        exact (x-z).norm_coe_le_norm _
      rw [hs' t h,norm_zero]
      exact norm_nonneg _
    have H := hb (f-g) _ (norm_nonneg _) hm hd
    rw [map_sub,ht,sub_zero] at H
    exact H
  have h₀ : ‖T f‖ ≤ ‖x-x‖ * B := closure_minimal hz hc h
  simpa using h₀

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
