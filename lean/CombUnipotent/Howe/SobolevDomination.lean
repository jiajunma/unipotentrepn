import CombUnipotent.Howe.SobolevFirst

/-!
# Bounds in a finite family of word seminorms

The test uses an arbitrary common upper bound on the chosen word
values. This permits empty families and avoids choosing any norm on
the smooth topology.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
open Finset

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {W : (E →L[ℂ] E) → Prop} {q f g : E → ℝ}

def Dominated (W : (E →L[ℂ] E) → Prop) (q f : E → ℝ) : Prop :=
  ∃ (s : Finset (E →L[ℂ] E)) (C : ℝ), 0 ≤ C ∧ (∀ T ∈ s, W T) ∧
    ∀ x r, 0 ≤ r → (∀ T ∈ s, q (T x) ≤ r) → f x ≤ C * r

namespace Dominated

theorem single {T : E →L[ℂ] E} (ht : W T) : Dominated W q (fun x ↦ q (T x)) :=
  ⟨{T},1,zero_le_one,by simpa using ht,fun x r _ h ↦ by simpa only [one_mul] using h T (mem_singleton_self _)⟩

theorem zero : Dominated W q (fun _ ↦ 0) :=
  ⟨∅,0,le_rfl,by simp,fun _ _ _ _ ↦ by simp⟩

theorem mono (h : Dominated W q f) (b : ∀ x, g x ≤ f x) : Dominated W q g := by
  obtain ⟨s,C,hC,hs,he⟩ := h
  exact ⟨s,C,hC,hs,fun x r hr ht ↦ (b x).trans (he x r hr ht)⟩

theorem scale (h : Dominated W q f) {c : ℝ} (hc : 0 ≤ c) :
    Dominated W q (fun x ↦ c * f x) := by
  obtain ⟨s,C,hC,hs,he⟩ := h
  exact ⟨s,c*C,mul_nonneg hc hC,hs,fun x r hr ht ↦
    (mul_le_mul_of_nonneg_left (he x r hr ht) hc).trans_eq (mul_assoc ..).symm⟩

theorem add (h : Dominated W q f) (h' : Dominated W q g) :
    Dominated W q (fun x ↦ f x + g x) := by
  obtain ⟨s,C,hC,hs,he⟩ := h
  obtain ⟨t,B,hB,ht,hu⟩ := h'
  refine ⟨s ∪ t,C+B,add_nonneg hC hB,fun R hR ↦ ?_,fun x r hr h ↦ ?_⟩
  · exact (mem_union.mp hR).elim (hs R) (ht R)
  rw [add_mul]
  exact add_le_add (he x r hr fun R hR ↦ h R (mem_union_left _ hR))
    (hu x r hr fun R hR ↦ h R (mem_union_right _ hR))

theorem sum {ι : Type} (s : Finset ι) (v : ι → E → ℝ)
    (h : ∀ i ∈ s, Dominated W q (v i)) :
    Dominated W q (fun x ↦ ∑ i ∈ s, v i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact zero
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

theorem comp (h : Dominated W q f) (T : E →L[ℂ] E) (ht : ∀ R, W R → W (R.comp T)) :
    Dominated W q (fun x ↦ f (T x)) := by
  obtain ⟨s,C,hC,hs,he⟩ := h
  refine ⟨s.image (fun R ↦ R.comp T),C,hC,?_,fun x r hr h ↦
    he (T x) r hr (fun R hR ↦ h _ (mem_image_of_mem _ hR))⟩
  intro R hR
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hR
  exact ht B (hs B hB)

theorem transfer (h : Dominated W q f) (hq : ∀ x, 0 ≤ q x) (T : E →L[ℂ] E)
    (ht : ∀ R, W R → Dominated W q (fun x ↦ q (R (T x)))) :
    Dominated W q (fun x ↦ f (T x)) := by
  obtain ⟨s,C,hC,hs,he⟩ := h
  have hd := sum s (fun R x ↦ q (R (T x))) fun R hR ↦ ht _ (hs R hR)
  exact (hd.scale hC).mono fun x ↦ he _ _ (sum_nonneg fun _ _ ↦ hq _)
    (fun R hR ↦ single_le_sum (f := fun R ↦ q (R (T x))) (fun _ _ ↦ hq _) hR)

end Dominated

end BMSZ.Howe.Sobolev
