import CombUnipotent.Analysis.TensorQuotient

/-!
# The infimum seminorm for a linear surjection

Its open balls are the images of the upstairs open balls, whether or
not the infimum in a given fiber is attained.
-/

noncomputable section
namespace BMSZ.Analysis.TensorQuotient
open Filter
open scoped Topology

variable {E U : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]

section
variable (A : E →ₗ[ℂ] U) (hA : Function.Surjective A) (p : Seminorm ℂ E)

private def costs (y : U) : Set ℝ := {c | ∃ x, A x = y ∧ p x = c}

include hA in
private theorem costs_nonempty (y : U) : (costs A p y).Nonempty := by
  obtain ⟨x,rfl⟩ := hA y
  exact ⟨p x,x,rfl,rfl⟩

private theorem costs_le (x : E) : sInf (costs A p (A x)) ≤ p x :=
  csInf_le ⟨0,by rintro _ ⟨y,_,rfl⟩; exact apply_nonneg _ _⟩ ⟨x,rfl,rfl⟩

def push : Seminorm ℂ U :=
  Seminorm.ofSMulLE (fun y ↦ sInf (costs A p y))
    (by
      refine le_antisymm ?_ (Real.sInf_nonneg ?_)
      · simpa using costs_le A p 0
      · rintro _ ⟨x,_,rfl⟩
        exact apply_nonneg p _)
    (by
      intro x y
      apply sub_le_iff_le_add.mp
      apply le_csInf (costs_nonempty A hA p x)
      rintro _ ⟨a,rfl,rfl⟩
      rw [sub_le_iff_le_add,← sub_le_iff_le_add']
      apply le_csInf (costs_nonempty A hA p y)
      rintro _ ⟨b,rfl,rfl⟩
      rw [sub_le_iff_le_add',← map_add]
      exact (costs_le A p _).trans (map_add_le_add p a b))
    (by
      intro c x
      by_cases hc : c = 0
      · subst c
        rw [zero_smul,norm_zero,zero_mul]
        simpa using costs_le A p 0
      have hc' := norm_pos_iff.mpr hc
      apply (div_le_iff₀' hc').mp
      apply le_csInf (costs_nonempty A hA p x)
      rintro _ ⟨a,rfl,rfl⟩
      rw [div_le_iff₀' hc',← map_smul_eq_mul,← map_smul]
      exact costs_le A p _)

theorem push_apply (x : E) : push A hA p (A x) ≤ p x := costs_le A p x

theorem push_le {z : U} {b : ℝ} (h : ∀ x, A x = z → b ≤ p x) : b ≤ push A hA p z := by
  apply le_csInf (costs_nonempty A hA p z)
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem push_ball (r : ℝ) : (push A hA p).ball 0 r = A '' p.ball 0 r := by
  ext z
  rw [Seminorm.mem_ball_zero]
  constructor
  · intro hz
    obtain ⟨_,⟨x,hx,rfl⟩,hy⟩ := exists_lt_of_csInf_lt (costs_nonempty A hA p z) hz
    exact ⟨x,p.mem_ball_zero.mpr hy,hx⟩
  · rintro ⟨x,hx,rfl⟩
    exact (push_apply A hA p x).trans_lt (p.mem_ball_zero.mp hx)

end

variable [TopologicalSpace E] [TopologicalSpace U] [IsTopologicalAddGroup U]

theorem continuous_push [ContinuousConstSMul ℂ U] (A : E →L[ℂ] U)
    (hA : Function.Surjective A) (ho : IsOpenMap A)
    {p : Seminorm ℂ E} (hp : Continuous p) : Continuous (push A.toLinearMap hA p) := by
  rw [Seminorm.continuous_iff one_pos,push_ball]
  simpa using ho.image_mem_nhds (Seminorm.ball_mem_nhds hp one_pos)

theorem open_of_basis [IsTopologicalAddGroup E]
    (A : E →L[ℂ] U) (hA : Function.Surjective A)
    {I : Type*} {p : I → Seminorm ℂ E}
    (hb : (𝓝 (0 : E)).HasBasis (fun _ : I ↦ True) (fun i ↦ (p i).ball 0 1))
    (hc : ∀ i, Continuous (push A.toLinearMap hA (p i))) :
    IsOpenMap A := by
  have h : 𝓝 (0 : U) ≤ Filter.map A (𝓝 0) := by
    intro s hs
    obtain ⟨i,_,hi⟩ := (hb.map A).mem_iff.mp hs
    have ht := Seminorm.ball_mem_nhds (hc i) one_pos
    rw [push_ball] at ht
    exact mem_of_superset ht hi
  rw [isOpenMap_iff_nhds_le]
  intro x
  rw [← map_add_left_nhds_zero x,← map_add_left_nhds_zero (A x),Filter.map_map]
  simpa only [Filter.map_map,Function.comp_def,map_add] using
    (Filter.map_mono (m := fun y ↦ A x + y) h)

end BMSZ.Analysis.TensorQuotient
