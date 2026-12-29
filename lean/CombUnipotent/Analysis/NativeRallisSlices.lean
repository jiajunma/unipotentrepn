import CombUnipotent.Howe.InjectiveLength

/-! # Length of sums of invariant submodules of the compact-finite part -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open MeasureTheory QuotientDual StarExact.Decay _root_.BMSZ.Analysis.SectionTen.Moment
open InductionStep InductionStep.ClassicalGroup Symplectic.RadialGrowth
open StarExact.IntegralTests BMSZ.Howe.Scale
open scoped Classical ContDiff

namespace HarishChandra
variable {V G K I E : Type} [Group G] [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {P : Paths V G I} {π : G →* (E →L[ℂ] E)}
  {i : K →* G} {D : Differential P π} {U W : Submodule ℂ E}

abbrev Slices (i : K →* G) (D : Differential P π) (U : Submodule ℂ E) :=
  {M : Submodule ℂ E // M ≤ U ∧ Stable i D M}

structure LengthOn (i : K →* G) (D : Differential P π) (U : Submodule ℂ E) : Prop where
  stable : Stable i D U
  acc : WellFounded ((· > ·) : Slices i D U → _ → Prop)
  dcc : WellFounded ((· < ·) : Slices i D U → _ → Prop)

theorem Stable.inter (a : Stable i D U) (b : Stable i D W) :
    Stable i D (U ⊓ W) :=
  ⟨inf_le_left.trans a.1, fun k x hx ↦ ⟨a.2.1 k x hx.1,b.2.1 k x hx.2⟩,
    fun j x hx ↦ ⟨a.2.2 j x hx.1,b.2.2 j x hx.2⟩⟩

theorem Stable.join (a : Stable i D U) (b : Stable i D W) :
    Stable i D (U ⊔ W) := by
  refine ⟨sup_le a.1 b.1, ?_, ?_⟩
  · intro k x hx
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (a.2.1 k u hu) (b.2.1 k w hw)
  intro j x hx
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (a.2.2 j u hu) (b.2.2 j w hw)

theorem LengthOn.sup (a : LengthOn i D U) (b : LengthOn i D W) :
    LengthOn i D (U ⊔ W) := by
  let f (M : Slices i D (U ⊔ W)) : Slices i D U :=
    ⟨U ⊓ M.val, inf_le_left, a.stable.inter M.prop.2⟩
  let l (M : Slices i D (U ⊔ W)) : Slices i D W :=
    ⟨W ⊓ (U ⊔ M.val), inf_le_left, b.stable.inter (a.stable.join M.prop.2)⟩
  have aux {M N : Slices i D (U ⊔ W)} (hmn : M < N) :
      f M < f N ∨ f M = f N ∧ l M < l N := by
    have hf : f M ≤ f N := inf_le_inf_left U (show M.val ≤ N.val from hmn.le)
    have hl : l M ≤ l N := inf_le_inf_left W (sup_le_sup_left (show M.val ≤ N.val from hmn.le) U)
    rcases hf.eq_or_lt with he|ht
    · refine Or.inr ⟨he, lt_of_le_not_ge hl fun hn ↦ hmn.not_ge ?_⟩
      intro x hx
      obtain ⟨u,hu,v,hv,hsum⟩ := Submodule.mem_sup.mp (N.prop.1 hx)
      have hv' : v ∈ (l N).val :=
        ⟨hv, Submodule.mem_sup.mpr ⟨-u, U.neg_mem hu, x, hx, by rw [← hsum, neg_add_cancel_left]⟩⟩
      obtain ⟨w,hw,m,hm,hvw⟩ := Submodule.mem_sup.mp (show v ∈ (l M).val from hn hv').2
      have hu' : x-m ∈ U := by
        rw [← hsum, ← hvw, ← add_assoc, add_sub_cancel_right]
        exact U.add_mem hu hw
      have hs : x-m ∈ (f N).val := ⟨hu', N.val.sub_mem hx (hmn.le hm)⟩
      rw [← he] at hs
      have eq := M.val.add_mem hs.2 hm
      rwa [sub_add_cancel] at eq
    exact Or.inl ht
  refine ⟨a.stable.join b.stable, ?_, ?_⟩
  · apply (InvImage.wf (fun M ↦ (f M, l M)) (a.acc.prod_lex b.acc)).mono
    intro N M hmn
    apply Prod.lex_def.mpr
    exact (aux hmn).imp_right fun h ↦ ⟨h.1.symm,h.2⟩
  apply (InvImage.wf (fun M ↦ (f M, l M)) (a.dcc.prod_lex b.dcc)).mono
  exact fun _ _ h ↦ Prod.lex_def.mpr (aux h)

end HarishChandra
end BMSZ.Analysis.SectionTen
