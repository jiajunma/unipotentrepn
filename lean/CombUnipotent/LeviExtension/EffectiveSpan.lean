import CombUnipotent.LeviExtension.EffectiveAmbient

/-! # Order of the regular and total coordinates in a finite relation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


open Submodule
variable {G S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
  [Module S U] [IsScalarTower ℂ S U] (A : Subalgebra ℂ (G → ℂ)) (T : Subalgebra ℂ (G → S))

theorem target_on_span (W : Submodule T (G → U)) (t : T) {x : G → U}
    (hx : x ∈ span A (W : Set (G → U))) : t.val • x ∈ span A (W : Set (G → U)) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_span (W.smul_mem t hx)
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    change t.val • (a.val • x) ∈ _
    rw [smul_comm]
    exact smul_mem _ a hx

theorem combined_on_span (W : Submodule T (G → U)) (b : combined A T)
    {x : G → U} (hx : x ∈ span A (W : Set (G → U))) :
    b • x ∈ span A (W : Set (G → U)) := by
  let L := span A (W : Set (G → U))
  suffices h : ∀ y ∈ L, b.val • y ∈ L from h x hx
  refine combined_induction A T (p := fun c ↦ ∀ y ∈ L, c • y ∈ L) b.property ?_ ?_ ?_ ?_
  · intro a ha y hy
    rw [promote_smul]
    exact L.smul_mem (⟨a,ha⟩ : A) hy
  · exact fun t ht _ hy ↦ target_on_span A T W ⟨t,ht⟩ hy
  · intro b c hb hc y hy
    rw [add_smul]
    exact L.add_mem (hb y hy) (hc y hy)
  · intro b c hb hc y hy
    rw [mul_smul]
    exact hb _ (hc y hy)

theorem combined_span (F : Set (G → U)) {x : G → U}
    (hx : x ∈ span (combined A T) F) :
    x ∈ span A (↑(span T F) : Set (G → U)) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_span (subset_span hx)
  | zero => exact zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul b x _ hx => exact combined_on_span A T _ b hx

end BMSZ.Theory.LeviExtension.Effective
