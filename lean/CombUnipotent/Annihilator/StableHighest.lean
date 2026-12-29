import CombUnipotent.Annihilator.HighestSkeleton

/-! # Finding a highest vector inside a prescribed finite Borel space -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag
open Module LieModule Wall
open scoped Classical

variable {D : LieData} {B : Flag D}

variable {M : Fibre D.U}

def BorelStable (B : Flag D) (M : Fibre D.U) (W : Submodule ℂ M.V) : Prop :=
  ∀ X : B.b, ∀ x ∈ W, M.d (D.gen X.val) x ∈ W

theorem BorelStable.highest {W : Submodule ℂ M.V} (hs : B.BorelStable M W)
    (hf : FiniteDimensional ℂ W) (hn : W ≠ ⊥) (R : B.Roots) :
    ∃ (ν : B.Weight) (v : M.V), v ∈ W ∧ v ≠ 0 ∧ R.relations ν ≤ PBW.relations M v := by
  let _ := B.restrictAction M
  have : LieModule ℂ B.b M.V := {
    smul_lie := by
      intro a X v
      change M.d (D.gen (a • X.val)) v = a • M.d (D.gen X.val) v
      rw [map_smul,map_smul,LinearMap.smul_apply]
    lie_smul := fun a X v ↦ map_smul (M.d (D.gen X.val)) a v }
  let U : LieSubmodule ℂ B.b M.V := {
    toSubmodule := W
    lie_mem := fun {X v} hv ↦ hs X v hv }
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hn
  have : FiniteDimensional ℂ U := hf
  have := B.solvable
  obtain ⟨χ,hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable ℂ B.b U
  obtain ⟨⟨v,hv⟩,hne⟩ := exists_ne (0 : weightSpace U χ)
  have hn' : v.val ≠ 0 := fun e ↦ hne (Subtype.ext (Subtype.ext e))
  have he : ∀ X : B.b, M.d (D.gen X.val) v.val = χ X • v.val :=
    fun X ↦ congrArg Subtype.val ((mem_weightSpace χ _).mp hv X)
  have hc := B.character χ (B.eigen_character hn' he)
  refine ⟨χ.comp B.intoBorel + R.rho,v.val,v.prop,hn',?_⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨X,rfl⟩
  change M.d (D.gen X.val - algebraMap ℂ D.U
    ((χ.comp B.intoBorel + R.rho - R.rho) (B.pr X))) v.val = 0
  rw [add_sub_cancel_right,map_sub,LinearMap.sub_apply,AlgHom.commutes,sub_eq_zero,he X,
    DFunLike.congr_fun hc X]
  rfl

theorem finite_borel (h : B.LocallyFinite M) (s : Finset M.V) :
    ∃ W : Submodule ℂ M.V, FiniteDimensional ℂ W ∧ (∀ x ∈ s, x ∈ W) ∧ B.BorelStable M W := by
  choose U hu hx hs using fun i : s ↦ h i.val
  refine ⟨⨆ i, U i,Module.Finite.of_fg (Submodule.fg_iSup U hu),?_,?_⟩
  · exact fun x hxs ↦ Submodule.mem_iSup_of_mem (⟨x,hxs⟩ : s) (hx _)
  intro X y hy
  let d := M.d (D.gen X.val)
  suffices le : ⨆ i, U i ≤ (⨆ i, U i).comap d from le hy
  exact iSup_le fun i v hv ↦ Submodule.mem_iSup_of_mem i (hs i X v hv)

end BMSZ.Counting.Continuation.AV.Flag
