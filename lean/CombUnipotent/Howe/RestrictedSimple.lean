import CombUnipotent.Howe.RestrictedOrder
import CombUnipotent.Howe.AlgebraicSchur

/-!
# Simplicity of the algebraic contragredient

A proper nonzero invariant subspace in the dual would give two
strict inclusions in the original irreducible module.
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open Analysis.SectionTen Analysis.SectionTen.HarishChandra ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable [FiniteDimensional ℂ V] (M : HC s X) (hs : ClassicalCover s)

theorem restricted_simple (hm : M.Irreducible) : (M.restrictedDual hs).Irreducible := by
  have := hm.1
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  obtain ⟨l,hl⟩ := M.restricted_separates hs hx
  refine ⟨⟨l,0,fun e ↦ hl (DFunLike.congr_fun (congrArg Subtype.val e) x)⟩,?_⟩
  intro D hd
  by_contra! hn
  have ht := M.polar_anti hs (M.finiteTypes_of_length hs hm.length)
  let A : (M.restrictedDual hs).Parts := ⟨⊥,(M.restrictedDual hs).bottom⟩
  let B : (M.restrictedDual hs).Parts :=
    ⟨⊤,⟨fun _ _ _ ↦ Submodule.mem_top,fun _ _ _ ↦ Submodule.mem_top⟩⟩
  let T : (M.restrictedDual hs).Parts := ⟨D,hd⟩
  have ha := ht (show A < T from bot_lt_iff_ne_bot.mpr hn.1)
  have hb := ht (show T < B from lt_top_iff_ne_top.mpr hn.2)
  exact (hm.2 _ (M.polarPart hs T).prop).elim
    (show (M.polarPart hs B).val < (M.polarPart hs T).val from hb).ne_bot
    (show (M.polarPart hs T).val < (M.polarPart hs A).val from ha).ne_top

end BMSZ.AC.HC
