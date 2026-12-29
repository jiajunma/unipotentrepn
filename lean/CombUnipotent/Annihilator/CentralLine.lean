import CombUnipotent.Annihilator.BorelCentral

/-! # A highest root for the subsystem vanishing on a Cartan element -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag
open Module LieModule Wall
open scoped Classical

variable {D : LieData} (B : Flag D)

variable {H : B.h} {α : B.Weight} {x : D.L}

theorem projection_kills (ha : α ≠ 0) (hx : B.HasRoot α x) (hb : x ∈ B.b) :
    B.pr ⟨x,hb⟩ = 0 := by
  obtain ⟨Y,hY⟩ := Function.ne_iff.mp (show (⇑α : B.h → ℂ) ≠ 0 from
    fun e ↦ ha (LinearMap.ext fun Y ↦ congrFun e Y))
  change α Y ≠ 0 at hY
  have e : ⁅B.intoBorel Y, (⟨x,hb⟩ : B.b)⁆ = α Y • (⟨x,hb⟩ : B.b) := Subtype.ext (hx.2 Y)
  have f := B.bracket (B.intoBorel Y) ⟨x,hb⟩
  rw [e,map_smul,smul_eq_zero] at f
  exact f.resolve_left hY

theorem in_fixed (h : B.Positive α) (hz : α H = 0) :
    ∃ x ∈ B.fixedKernel H, x ≠ 0 := by
  obtain ⟨ha,x,hb,hx⟩ := h
  have e : x ∈ B.fixedBorel H := ⟨hb,by rw [hx.2 H,hz,zero_smul]⟩
  exact ⟨x,⟨e,B.projection_kills ha hx hb⟩,hx.1⟩

theorem fixed_eigen (h : B.Positive α) (hz : α H = 0) :
    ∃ (x : D.L) (χ : Dual ℂ (B.fixedBorel H)),
      x ∈ B.fixedKernel H ∧ x ≠ 0 ∧ ∀ Y : B.fixedBorel H, ⁅Y.val,x⁆ = χ Y • x := by
  obtain ⟨u,hu,hne⟩ := B.in_fixed h hz
  let V := B.fixedKernel H
  have : Nontrivial V := nontrivial_of_ne (⟨u,hu⟩ : V) 0 (fun e ↦ hne (congrArg Subtype.val e))
  have : FiniteDimensional ℂ V := inferInstanceAs (FiniteDimensional ℂ V.toSubmodule)
  have := B.fixed_solvable H
  obtain ⟨χ,hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable ℂ (B.fixedBorel H) V
  obtain ⟨⟨v,hv⟩,hne⟩ := exists_ne (0 : weightSpace V χ)
  refine ⟨v.val,χ,v.prop,fun e ↦ hne (Subtype.ext (Subtype.ext e)),fun Y ↦ ?_⟩
  exact congrArg Subtype.val ((mem_weightSpace χ _).mp hv Y)

theorem fixed_positive (h : B.Positive α) (hz : α H = 0) :
    ∃ β : B.Weight, B.Positive β ∧ β H = 0 ∧
      ∃ e : D.L, B.HasRoot β e ∧ ∀ y ∈ B.fixedBorel H, ∃ c : ℂ, ⁅y,e⁆ = c • e := by
  obtain ⟨x,χ,hx,hn,he⟩ := B.fixed_eigen h hz
  obtain ⟨hb,hp⟩ := hx
  let β := χ.comp (LieSubalgebra.inclusion (B.fixed_cartan H)).toLinearMap
  have hy : B.HasRoot β x := ⟨hn,fun Y ↦ he ⟨Y.val,B.fixed_cartan H Y.prop⟩⟩
  have hβ : β ≠ 0 := by
    intro h0
    have hc : x ∈ B.h := by
      rw [← B.cartan.self_normalizing]
      apply (B.h.mem_normalizer_iff' _).mpr
      intro y hy'
      rw [hy.2 ⟨y,hy'⟩,h0,LinearMap.zero_apply,zero_smul]
      exact B.h.zero_mem
    exact hn (congrArg Subtype.val ((B.fixes ⟨x,hc⟩).symm.trans hp))
  have hH : β H = 0 := (smul_eq_zero.mp ((hy.2 H).symm.trans hb.2)).resolve_right hn
  exact ⟨β,⟨hβ,x,B.fixed_le H hb,hy⟩,hH,x,hy,fun y hm ↦ ⟨_,he ⟨y,hm⟩⟩⟩

end BMSZ.Counting.Continuation.AV.Flag
