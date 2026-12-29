import CombUnipotent.Analysis.NativeRallisDilationSections

/-! # Uniform estimates along compact words -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell OpenCell.Compact
variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  {S : Subgroup K} {χ : S → ℂ} {D : Finset (ℝ → K)}
  {f g : C(K,ℂ)} {d : ℝ → K} {a : ℝ}

def Slope (D : Finset (ℝ → K)) (f : C(K,ℂ)) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ d ∈ D, ∃ g, ‖g‖ ≤ a ∧ Derivative d f g

omit [IsTopologicalGroup K] in
theorem Bound.slope (h : Bound χ D 1 f a) : Slope D f a := by
  refine ⟨(norm_nonneg _).trans h.zero.2,fun d hd ↦ ?_⟩
  obtain ⟨v,hv,he⟩ := h.2 d hd
  exact ⟨v,hv.zero.2,he⟩

omit [IsTopologicalGroup K] in
theorem along (hd : Direction d) (h : Derivative d f g) (hg : ‖g‖ ≤ a) (k : K) (t : ℝ) :
    ‖f (k*d t) - f k‖ ≤ a * ‖t‖ := by
  have e := Extension.Direction.full hd h k
  have he := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ (e s).differentiableAt)
    (fun s _ ↦ by rw [(e s).deriv]; exact (g.norm_coe_le_norm _).trans hg)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ 0) (Set.mem_univ t)
  simpa only [hd.zero,mul_one,sub_zero] using he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → K}

omit [IsTopologicalGroup K] in
theorem word_bound (h : Extension.Product {e | Direction e} u) :
    ∃ (D : Finset (ℝ → K)) (A : ℝ), 0 ≤ A ∧ (∀ d ∈ D, Direction d) ∧
      ∀ ⦃f a⦄, Slope D f a → ∀ z k, ‖f (k*u z) - f k‖ ≤ A * ‖z‖ * a := by
  induction h with
  | unit => exact ⟨∅,0,le_rfl,by simp,fun _ _ _ _ _ ↦ by simp⟩
  | @step v hv d hd _ L ih =>
    obtain ⟨D,A,hA,hD,hv⟩ := ih
    refine ⟨insert d D,A+‖L‖,by positivity,?_,?_⟩
    · simpa only [Finset.forall_mem_insert] using And.intro hd hD
    intro f a h z k
    have h₀ : Slope D f a := ⟨h.1,fun e he ↦ h.2 e (Finset.mem_insert_of_mem he)⟩
    obtain ⟨g,hg,he⟩ := h.2 d (Finset.mem_insert_self _ _)
    rw [← mul_assoc,add_mul,add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f (k*v z)) _).trans ?_
    have h₁ := (along hd he hg (k*v z) (L z)).trans
      (mul_le_mul_of_nonneg_left (L.le_opNorm z) h.1)
    linarith [hv h₀ z k]

end BMSZ.Analysis.StarExact.Dilation
