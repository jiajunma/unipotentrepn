import CombUnipotent.Analysis.NativeGenerators

/-! # Finite sums of modules with the ascending chain condition -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock

variable {X I : Type} [AddCommGroup X] [Module ℂ X] {D : I → Module.End ℂ X}
  {U V : Submodule ℂ X}

theorem InvariantUnder.sup (h : InvariantUnder D U) (g : InvariantUnder D V) :
    InvariantUnder D (U ⊔ V) := by
  intro i x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (h i _ hu) (g i _ hv)

theorem NoetherianAction.sup (h : NoetherianAction D U) (g : NoetherianAction D V) :
    NoetherianAction D (U ⊔ V) := by
  let f (A : InvariantParts D (U ⊔ V)) : InvariantParts D U :=
    ⟨U ⊓ A.val, inf_le_left, fun i x hx ↦ ⟨h.stable i x hx.1, A.prop.2 i x hx.2⟩⟩
  let l (A : InvariantParts D (U ⊔ V)) : InvariantParts D V :=
    ⟨V ⊓ (U ⊔ A.val), inf_le_left,
      fun i x hx ↦ ⟨g.stable i x hx.1, (h.stable.sup A.prop.2) i x hx.2⟩⟩
  refine ⟨h.stable.sup g.stable, ?_⟩
  apply (InvImage.wf (fun A ↦ (f A, l A)) (h.acc.prod_lex g.acc)).mono
  intro N M hmn
  have hf : f M ≤ f N := inf_le_inf_left U (show M.val ≤ N.val from hmn.le)
  have hl : l M ≤ l N := inf_le_inf_left V (sup_le_sup_left (show M.val ≤ N.val from hmn.le) U)
  apply Prod.lex_def.mpr
  rcases hf.eq_or_lt with he|ht
  · refine Or.inr ⟨he.symm, lt_of_le_not_ge hl fun hn ↦ hmn.not_ge ?_⟩
    intro x hx
    obtain ⟨u, hu, v, hv, hsum⟩ := Submodule.mem_sup.mp (N.prop.1 hx)
    have hv' : v ∈ (l N).val :=
      ⟨hv, Submodule.mem_sup.mpr ⟨-u, U.neg_mem hu, x, hx, by rw [← hsum, neg_add_cancel_left]⟩⟩
    obtain ⟨w, hw, m, hm, hvw⟩ := Submodule.mem_sup.mp (show v ∈ (l M).val from hn hv').2
    have hu' : x-m ∈ U := by
      rw [← hsum, ← hvw, ← add_assoc, add_sub_cancel_right]
      exact U.add_mem hu hw
    have hs : x-m ∈ (f N).val := ⟨hu', N.val.sub_mem hx (hmn.le hm)⟩
    rw [← he] at hs
    have eq := M.val.add_mem hs.2 hm
    rwa [sub_add_cancel] at eq
  exact Or.inl ht

theorem NoetherianAction.finite_sum {J : Type} (s : Finset J) (F : J → Submodule ℂ X)
    (h : ∀ j ∈ s, NoetherianAction D (F j)) :
    NoetherianAction D (⨆ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot]
    refine ⟨fun _ x hx ↦ by change x = 0 at hx; simp [hx], ?_⟩
    refine ⟨fun M ↦ Acc.intro M fun N hlt ↦ False.elim (hlt.not_ge ?_)⟩
    exact N.prop.1.trans bot_le
  | @insert j s hj ih =>
    rw [Finset.iSup_insert]
    exact (h _ (Finset.mem_insert_self _ _)).sup (ih fun i hi ↦ h _ (Finset.mem_insert_of_mem hi))

end BMSZ.Analysis.SectionTen.Moment.Fock
