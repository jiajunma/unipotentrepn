import CombUnipotent.Analysis.QuotientDualGrowth

/-! # Transfer of the comparison criterion from the Hausdorff coinvariant lifts -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open MeasureTheory Topology

section
variable {H U : Type*} [Group H] [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [IsTopologicalAddGroup U] {S T : Submodule ℂ U}
  {a : H →* ((U ⧸ S) →L[ℂ] (U ⧸ S))} {b : H →* ((U ⧸ T) →L[ℂ] (U ⧸ T))}

/-- Two descents of the same operators are compatible with the canonical quotient. -/
theorem descend_quotient (h : S ≤ T) (P : H → U →L[ℂ] U)
    (hs : ∀ g x, a g (S.mkQ x) = S.mkQ (P g x))
    (ht : ∀ g x, b g (T.mkQ x) = T.mkQ (P g x)) :
    ∃ f : (U ⧸ S) →L[ℂ] (U ⧸ T), Function.Surjective f ∧
      IsOpenMap f ∧ (∀ x, f (S.mkQ x) = T.mkQ x) ∧ ∀ g u, f (a g u) = b g (f u) := by
  obtain ⟨f,hf,ho,he⟩ := quotient_projection h
  refine ⟨f,hf.surjective,ho,he,fun g u ↦ ?_⟩
  obtain ⟨x,rfl⟩ := S.mkQ_surjective u
  rw [hs,he,he,ht]

end

variable {H K X Y E F W : Type*} [Group H] [Group K]
  [TopologicalSpace H] [MeasurableSpace H] {dg : Measure H}
  [TopologicalSpace K] [MeasurableSpace K] {dk : Measure K}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul ℂ E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {ρ : H →* (W →L[ℂ] W)} {i : K →* H} {r : H → ℝ}
  {D : Pairing E F}
  {a : H →* ((E ⧸ D.ker) →L[ℂ] (E ⧸ D.ker))}
  {b : H →* ((F ⧸ D.flip.ker) →L[ℂ] (F ⧸ D.flip.ker))}
  {C : Pairing (E ⧸ D.ker) W}

/-- No separate assertions of admissibility or generation on either
matrix integral quotient are required. The actions of the remaining group
on the two Hausdorff quotients and their CW properties are external. -/
theorem GeneratedCriterion.of_coinvariants
    (hc : Continuous (fun p : E × F ↦ D p.1 p.2))
    {α : X → E →L[ℂ] E} {β : Y → F →L[ℂ] F}
    (hl : ∀ g x y, D (α g x) y = D x y) (hr : ∀ g x y, D x (β g y) = D x y)
    (P : H → E →L[ℂ] E) (Q : H → F →L[ℂ] F)
    (ha : ∀ g x, a g (D.ker.mkQ x) = D.ker.mkQ (P g x))
    (hb : ∀ g x, b g (D.flip.ker.mkQ x) = D.flip.ker.mkQ (Q g x))
    {p : H →* ((E ⧸ relations α) →L[ℂ] (E ⧸ relations α))}
    {q : H →* ((F ⧸ relations β) →L[ℂ] (F ⧸ relations β))}
    (hp : ∀ g x, p g ((relations α).mkQ x) = (relations α).mkQ (P g x))
    (hq : ∀ g x, q g ((relations β).mkQ x) = (relations β).mkQ (Q g x))
    (hi : Continuous i) (h₁ : Admissible dk i p)
    (h₂ : SchwartzGenerated dg r i q) (h₃ : SchwartzGenerated dg r i ρ)
    (h₄ : Paired a ρ C) : GeneratedCriterion dg dk r i a b ρ C := by
  obtain ⟨f,hf,_,_,he⟩ := descend_quotient (coinvariant_kernel D hc α hl) P hp ha
  obtain ⟨g,hg,_,_,he'⟩ := descend_quotient
    (coinvariant_kernel D.flip (hc.comp continuous_swap) β (fun x y z ↦ hr x z y)) Q hq hb
  exact ⟨hi,h₁.descend f hf he,h₂.descend g hg he',h₃,h₄⟩

end BMSZ.Analysis.QuotientDual
