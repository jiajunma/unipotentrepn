import CombUnipotent.Howe.DenseLength

/-!
# A dense image factoring through a finite length representation

Only inclusion of the two kernels is required. The quotient by the
first kernel has finite length by injection into the given smooth
representation. The induced dense map is therefore surjective.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.Scale StarExact QuotientDual
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

variable {S : ClassicalGroup} {d : S.CoverData}
  {E F X : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  {π : S.G →* (E →L[ℂ] E)} {σ : S.G →* (F →L[ℂ] F)} {τ : S.G →* (X →L[ℂ] X)}

theorem dense_factor (a : SmoothModerate S π) (b : SmoothModerate S σ)
    (c : CasselmanWallach d τ) (p : E →L[ℂ] X) (hp : ∀ g x, p (π g x) = τ g (p x))
    (q : E →L[ℂ] F) (hq : ∀ g x, q (π g x) = σ g (q x))
    (hk : p.ker ≤ q.ker) (hd : DenseRange q) : Function.Surjective q := by
  have := a.poly
  have := a.separated
  have := a.count
  have := c.separated
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have := p.isClosed_ker
  have := first_quotient p.ker
  have stable (g : S.G) (x : E) (hx : x ∈ p.ker) : π g x ∈ p.ker := by
    change p (π g x) = 0
    rw [hp,show p x = 0 from hx,map_zero]
  let ρ := Globalization.quotient π p.ker stable
  let u := p.ker.liftQL p le_rfl
  let v := p.ker.liftQL q hk
  have e : SmoothModerate S ρ := a.descend p.ker.mkQL p.ker.isOpenMap_mkQ
    p.ker.mkQ_surjective (fun _ _ ↦ rfl) (QuotientAddGroup.completeSpace_right _ p.ker.toAddSubgroup)
  have hu : Function.Injective u := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := p.ker.mkQ_surjective y
    exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_ker.mpr hy)
  have hc : CasselmanWallach d ρ := injective_length e c u hu (by
    intro g y
    obtain ⟨x,rfl⟩ := p.ker.mkQ_surjective y
    exact hp _ _)
  have hv : ∀ g y, v (ρ g y) = σ g (v y) := by
    intro g y
    obtain ⟨x,rfl⟩ := p.ker.mkQ_surjective y
    exact hq _ _
  have dv : DenseRange v := by
    intro y
    refine closure_mono ?_ (hd y)
    rintro _ ⟨x,rfl⟩
    exact ⟨p.ker.mkQ x,rfl⟩
  intro y
  obtain ⟨z,hz⟩ := dense_surjective hc b v hv dv y
  obtain ⟨x,rfl⟩ := p.ker.mkQ_surjective z
  exact ⟨x,hz⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
