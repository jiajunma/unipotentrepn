import CombUnipotent.AC.HCIrreducible
import CombUnipotent.AC.Source
import CombUnipotent.AC.ScalarShift

/-!
# Schur's lemma for the algebraic real pair

Simplicity uses both compact and infinitesimal actions, including the
components of the compact cover. The good filtration supplies the
countable exhaustion needed in the scalar shift argument.
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment Fock
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V X Y G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {M : HC s X} {N : HC s Y}

def Isomorphic (M : HC s X) (N : HC s Y) : Prop :=
  ∃ e : X ≃ₗ[ℂ] Y, Respects M N e.toLinearMap

theorem Irreducible.length (h : M.Irreducible) : M.FiniteLength := by
  classical
  let f := fun U : M.Parts ↦ if U.val = ⊥ then (0:ℕ) else 1
  let g := fun U : M.Parts ↦ if U.val = ⊥ then (1:ℕ) else 0
  have step (U T : M.Parts) (e : U < T) : U.val = ⊥ ∧ T.val ≠ ⊥ := by
    have he : U.val < T.val := e
    exact ⟨(h.2 _ U.prop).resolve_right he.ne_top,he.ne_bot⟩
  constructor
  · apply (InvImage.wf g (wellFounded_lt (α := ℕ))).mono
    intro U T e
    obtain ⟨ht,hu⟩ := step T U e
    change g U < g T
    simp [g,hu,ht]
  apply (InvImage.wf f (wellFounded_lt (α := ℕ))).mono
  intro U T e
  obtain ⟨hu,ht⟩ := step U T e
  change f U < f T
  simp [f,hu,ht]

theorem Respects.bijective {f : X →ₗ[ℂ] Y} (hf : Respects M N f) (hx : M.Irreducible)
    (hy : N.Irreducible) (hn : f ≠ 0) : Function.Bijective f :=
  ⟨LinearMap.ker_eq_bot.mp ((hx.2 _ hf.ker).resolve_right fun e ↦ hn (LinearMap.ker_eq_top.mp e)),
   LinearMap.range_eq_top.mp ((hy.2 _ hf.range).resolve_left fun e ↦ hn (LinearMap.range_eq_bot.mp e))⟩

theorem Irreducible.scalar [FiniteDimensional ℂ V] (h : M.Irreducible)
    {T : End ℂ X} (ht : Respects M M T) : ∃ c : ℂ, ∀ x, T x = c • x := by
  obtain ⟨F,hF,_⟩ := M.exists_good h.length
  have := h.1
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  obtain ⟨a,ha⟩ := ClassicalOrbit.singular_shift hx F.space hF.finite hF.exhaustive T
  let B := T - a • LinearMap.id
  have hb : Respects M M B := by
    constructor
    · intro g y
      change T (M.K g y) - a • M.K g y = M.K g (T y - a • y)
      rw [ht.compact,map_sub,map_smul]
    intro Z y
    change T (M.D Z y) - a • M.D Z y = M.D Z (T y - a • y)
    rw [ht.lie,map_sub,map_smul]
  have he : B = 0 := by_contra fun hn ↦ ha (hb.bijective h h hn)
  exact ⟨a,fun y ↦ sub_eq_zero.mp (DFunLike.congr_fun he y)⟩

end BMSZ.AC.HC
