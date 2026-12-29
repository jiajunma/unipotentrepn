import CombUnipotent.Analysis.NativeRallisSourceEstimate

/-! # Finite tests by compact differential words -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
variable {E I : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

inductive CompactProduct (D : I → E →L[ℂ] E) : (E →L[ℂ] E) → Prop
  | id : CompactProduct D (.id ℂ E)
  | step {T : E →L[ℂ] E} (ht : CompactProduct D T) (i : I) : CompactProduct D (T.comp (D i))

def Tested (p : Seminorm ℂ E) (D : I → E →L[ℂ] E) (f : E → ℝ) : Prop :=
  ∃ (s : Finset (E →L[ℂ] E)) (c : ℝ), 0 ≤ c ∧ (∀ T ∈ s, CompactProduct D T) ∧
    ∀ x r, 0 ≤ r → (∀ T ∈ s, p (T x) ≤ r) → f x ≤ c * r

variable {p : Seminorm ℂ E} {D : I → E →L[ℂ] E} {f g : E → ℝ}

theorem Tested.base (p : Seminorm ℂ E) (D : I → E →L[ℂ] E) : Tested p D p := by
  refine ⟨{.id ℂ E},1,zero_le_one,?_,fun x r _ h ↦ ?_⟩
  · intro T ht
    rw [Finset.mem_singleton] at ht
    exact ht.symm ▸ CompactProduct.id
  simpa using h (.id ℂ E) (Finset.mem_singleton_self _)

theorem Tested.mono (h : Tested p D f) (he : ∀ x, g x ≤ f x) : Tested p D g := by
  obtain ⟨s,c,hc,hs,hb⟩ := h
  exact ⟨s,c,hc,hs,fun x r hr h ↦ (he x).trans (hb x r hr h)⟩

theorem Tested.add (h : Tested p D f) (k : Tested p D g) :
    Tested p D (fun x ↦ f x + g x) := by
  obtain ⟨s,c,hc,hs,hf⟩ := h
  obtain ⟨t,b,hb,ht,hg⟩ := k
  refine ⟨s ∪ t,c+b,add_nonneg hc hb,?_,fun x r hr ha ↦ ?_⟩
  · exact fun T hT ↦ (Finset.mem_union.mp hT).elim (hs T) (ht T)
  rw [add_mul]
  exact add_le_add (hf x r hr fun T hT ↦ ha T (Finset.mem_union_left _ hT))
    (hg x r hr fun T hT ↦ ha T (Finset.mem_union_right _ hT))

theorem Tested.mul (h : Tested p D f) {a : ℝ} (ha : 0 ≤ a) :
    Tested p D (fun x ↦ a * f x) := by
  obtain ⟨s,c,hc,hs,hf⟩ := h
  refine ⟨s,a*c,mul_nonneg ha hc,hs,fun x r hr h ↦ ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf x r hr h) ha

theorem Tested.pre (h : Tested p D f) (i : I) : Tested p D (fun x ↦ f (D i x)) := by
  obtain ⟨s,c,hc,hs,hf⟩ := h
  refine ⟨s.image (fun T ↦ T.comp (D i)),c,hc,?_,fun x r hr h ↦ ?_⟩
  · intro T hT
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hT
    exact (hs S hS).step _
  exact hf (D i x) r hr fun T hT ↦ h _ (Finset.mem_image_of_mem _ hT)

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
