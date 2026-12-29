import CombUnipotent.Analysis.ThetaVacuum

/-!
# From the two oscillator spans to an arbitrary scalar quotient

Use the source compact character to test cyclicity and the target
compact character to test uniqueness. The source group can act by
any character compatible with the vacuum on the quotient.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion

variable {H K G J : Type*} [Group H] [Group K] [Group G] [Group J]
  {W X : Type*} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

/-- A closed space containing the vacuum and all compact character
differences exhausts the oscillator if stable by the opposite group. -/
def Spans (r : K →* (W →L[ℂ] W)) (χ : K →* ℂ)
    (T : G →* (W →L[ℂ] W)) (e : W) : Prop :=
  ∀ U : Submodule ℂ W, IsClosed (U : Set W) → e ∈ U →
    (∀ k w, r k w - χ k • w ∈ U) → (∀ g w, w ∈ U → T g w ∈ U) → U = ⊤

variable {S : H →* (W →L[ℂ] W)} {T : G →* (W →L[ℂ] W)} {π : G →* (X →L[ℂ] X)}
  {e : W} {ι : K →* H} {j : J →* G} {α : K →* ℂ} {β : J →* ℂ}
  (q : W →L[ℂ] X) (hq : Function.Surjective q) (ht : ∀ g w, q (T g w) = π g (q w))
  (hs : ∀ h, ∃ z : ℂ, ∀ w, q (S h w) = z • q w)

include hq ht hs in
theorem Spans.cyclic (h : Spans (S.comp ι) α T e) (he : q e ≠ 0)
    (ha : ∀ k, S (ι k) e = α k • e) : Cyclic π (q e) := by
  intro U hU hv hg
  have hu : U.comap q.toLinearMap = ⊤ := by
    apply h _ (hU.preimage q.continuous) hv
    · intro k w
      obtain ⟨z,hz⟩ := hs (ι k)
      have hz' := hz e
      rw [ha,map_smul] at hz'
      have hh := smul_left_injective ℂ he hz'
      change q (S (ι k) w - α k • w) ∈ U
      rw [map_sub,map_smul,hz,hh,sub_self]
      exact U.zero_mem
    intro g w hw
    change q (T g w) ∈ U
    rw [ht]
    exact hg g _ hw
  apply top_unique
  intro x _
  obtain ⟨w,rfl⟩ := hq x
  exact show w ∈ U.comap q.toLinearMap from hu.symm ▸ Submodule.mem_top

include hq ht hs in
theorem Spans.unique (h : Spans (T.comp j) β S e) : Unique (π.comp j) β (q e) := by
  intro U hU hv hg
  have hu : U.comap q.toLinearMap = ⊤ := by
    apply h _ (hU.preimage q.continuous) hv
    · intro k w
      change q (T (j k) w - β k • w) ∈ U
      rw [map_sub,ht,map_smul]
      exact hg k (q w)
    intro g w hw
    obtain ⟨z,hz⟩ := hs g
    change q (S g w) ∈ U
    rw [hz]
    exact U.smul_mem _ hw
  apply top_unique
  intro x _
  obtain ⟨w,rfl⟩ := hq x
  exact show w ∈ U.comap q.toLinearMap from hu.symm ▸ Submodule.mem_top

end BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
