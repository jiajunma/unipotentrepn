import CombUnipotent.Analysis.NativeSeparation

/-!
# The annihilator on Harish-Chandra submodules

Differentiation of the invariant bilinear pairing gives transpose
operators with a minus sign. Compact finite separation then reverses
strict inclusions, including for nonclosed algebraic submodules.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open QuotientDual StarExact.Decay Moment

variable {G K E Y V I : Type} [Group G] [Group K]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [AddCommGroup V] [Module ℂ V]
  {π : G →* (E →L[ℂ] E)} {σ : G →* (Y →L[ℂ] Y)} {J : Pairing E Y}
  {i : K →* G} {P : Paths V G I} {D : Differential P π} {B : Differential P σ}
  (b : QuotientDual.Paired π σ J) (hinv : ∀ j t, (P.line j t)⁻¹ = P.line j (-t))

include b hinv in
theorem transpose (D : Differential P π) (B : Differential P σ) (j : I) (x : E) (y : Y) :
    J x (B.atLine j y) = -J (D.atLine j x) y := by
  let L : E →L[ℂ] ℂ := ⟨J.flip y, b.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let R : Y →L[ℂ] ℂ := ⟨J x, b.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have h := (D.deriv j x L).scomp_of_eq (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg (by simp)
  simp only [Function.comp_def, Pi.neg_apply, neg_smul, one_smul] at h
  have r := B.deriv j y R
  change HasDerivAt (fun t ↦ J x (σ (P.line j t) y)) (J x (B.atLine j y)) 0 at r
  simp only [b.adjoint, hinv] at r
  exact r.unique h

include b hinv in
theorem descending_of_paired
    (hB : Stable (π := σ) i B (finiteSpace i σ))
    (acc : WellFounded ((· > ·) : Parts (π := σ) i B → _ → Prop))
    (sep : ∀ (M : Parts (π := π) i D) (x : E), x ∈ finiteSpace i π → x ∉ M.val →
      ∃ y ∈ finiteSpace i σ, (∀ u ∈ M.val, J u y = 0) ∧ J x y ≠ 0) :
    WellFounded ((· < ·) : Parts (π := π) i D → _ → Prop) := by
  let ann (M : Parts (π := π) i D) :=
    finiteSpace i σ ⊓ ⨅ x : M.val, LinearMap.ker (J x)
  have mem (M : Parts (π := π) i D) (y) :
      y ∈ ann M ↔ y ∈ finiteSpace i σ ∧ ∀ u ∈ M.val, J u y = 0 := by
    simp only [ann, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
  have stable (M) : Stable (π := σ) i B (ann M) := by
    refine ⟨inf_le_left, ?_, ?_⟩
    · intro k y hy
      obtain ⟨hy, ht⟩ := (mem M y).mp hy
      refine (mem _ _).mpr ⟨hB.2.1 _ _ hy, fun x hx ↦ ?_⟩
      rw [b.adjoint, ← map_inv]
      exact ht _ (M.prop.2.1 _ _ hx)
    intro j y hy
    obtain ⟨hy, ht⟩ := (mem M y).mp hy
    refine (mem _ _).mpr ⟨hB.2.2 _ _ hy, fun x hx ↦ ?_⟩
    rw [transpose b hinv D B, ht _ (M.prop.2.2 _ _ hx), neg_zero]
  let f (M) : Parts (π := σ) i B := ⟨ann M, stable M⟩
  apply (InvImage.wf f acc).mono
  intro M N h
  change ann N < ann M
  refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨hy, ht⟩ := (mem N y).mp hy
    exact (mem M y).mpr ⟨hy, fun x hx ↦ ht _ (h.le hx)⟩
  intro he
  obtain ⟨x, hx, hn⟩ := exists_mem_notMem_of_lt (show M.val < N.val from h)
  obtain ⟨y, hy, hM, hxy⟩ := sep M x (N.prop.1 hx) hn
  exact hxy (((mem N y).mp (he ((mem M y).mpr ⟨hy, hM⟩))).2 x hx)

end BMSZ.Analysis.SectionTen.HarishChandra
