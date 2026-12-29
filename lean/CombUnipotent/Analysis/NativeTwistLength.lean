import CombUnipotent.Analysis.NativeTwistDirection

/-! # Harish-Chandra submodules under arbitrary unitary twists -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra
open Symplectic OpenCell Moment QuotientDual StarExact.Decay
open scoped ContDiff

variable {E V I G K : Type} [Group G] [TopologicalSpace G] [Group K]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] [AddCommGroup V] [Module ℂ V] {i : K →* G}
  {P : Paths V G I} {π : G →* (E →L[ℂ] E)}
  (γ : UnitaryCharacter G) (hp : ∀ j, Compact.Direction (P.line j))

/-- A general continuous unitary character contributes a scalar derivative,
which need not vanish. -/
def twistDifferential (D : Differential P π) : Differential P (γ.twist π) where
  atLine j := deriv (fun t ↦ γ.val (P.line j t)) 0 • LinearMap.id + D.atLine j
  deriv j x L := by
    have hc := ((γ.smooth _ (hp j)).differentiable (by simp) 0).hasDerivAt
    have ht := hc.mul (D.deriv j x L)
    rw [(hp j).zero, map_one, map_one, one_mul] at ht
    change HasDerivAt (fun t ↦ L (γ.val (P.line j t) • π (P.line j t) x))
      (L (deriv (fun t ↦ γ.val (P.line j t)) 0 • x + D.atLine j x)) 0
    simp only [map_smul, map_add, smul_eq_mul]
    exact ht

theorem twist_stable (D : Differential P π) (M : Submodule ℂ E) :
    Stable (π := γ.twist π) i (twistDifferential (π := π) γ hp D) M ↔
      Stable (π := π) i D M := by
  simp only [Stable,γ.twist_finite,γ.twist_mem]
  constructor
  · rintro ⟨hf,hk,hd⟩
    refine ⟨hf,hk,fun j x hx ↦ ?_⟩
    have h := hd j x hx
    change deriv (fun t ↦ γ.val (P.line j t)) 0 • x + D.atLine j x ∈ M at h
    exact (M.add_mem_iff_right (M.smul_mem _ hx)).mp h
  rintro ⟨hf,hk,hd⟩
  exact ⟨hf,hk,fun j x hx ↦ M.add_mem (M.smul_mem _ hx) (hd j x hx)⟩

theorem FiniteLength.twist {D : Differential P π} (h : FiniteLength (π := π) i D) :
    FiniteLength (π := γ.twist π) i (twistDifferential (π := π) γ hp D) := by
  let f (N : Parts (π := γ.twist π) i (twistDifferential (π := π) γ hp D)) :
      Parts (π := π) i D := ⟨N.val,(twist_stable (π := π) γ hp D _).mp N.prop⟩
  have hs : StrictMono f := fun _ _ hlt ↦ hlt
  refine ⟨?_,(InvImage.wf f h.acc).mono (fun _ _ hlt ↦ hs hlt),
    (InvImage.wf f h.dcc).mono (fun _ _ hlt ↦ hs hlt)⟩
  rw [γ.twist_finite,twist_stable]
  exact h.stable

end BMSZ.Analysis.SectionTen.HarishChandra
