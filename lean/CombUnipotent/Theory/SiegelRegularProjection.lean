import CombUnipotent.Theory.SiegelRegularSummand

/-! # An intertwiner obtained by separating a summand -/

noncomputable section

namespace BMSZ.Theory.SiegelRegular
open Module
open scoped Classical

variable {H : Type} [Group H]
  {U V W : Submodule ℂ (H → ℂ)}

theorem Summand.copy {g : H} (s : Summand g U V W)
    (u : Simple U) (v : Stable V) (w : Stable W) : Nonempty (Copy U W) := by
  choose p hp he using s.project u v w
  let f : U →ₗ[ℂ] (H → ℂ) :=
    { toFun := p
      map_add' := by
        intro a b
        apply s.unique (hp _) (W.add_mem (hp _) (hp _)) (he _)
        rw [Submodule.coe_add,map_add,add_sub_add_comm]
        exact V.add_mem (he _) (he _)
      map_smul' := by
        intro c a
        apply s.unique (hp _) (W.smul_mem c (hp _)) (he _)
        rw [Submodule.coe_smul_of_tower,map_smul,← smul_sub]
        exact V.smul_mem _ (he _) }
  refine ⟨f,hp,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have hx := he a
    change p a = 0 at ha
    rw [ha,sub_zero] at hx
    exact Subtype.ext (s.separate u v a.prop hx)
  intro k a b hk
  apply s.unique (hp _) (w k _ (hp a)) (he b)
  rw [hk,← commute,← map_sub]
  exact v k _ (he a)

theorem Stable.subsum (u : Stable U) (s : Finset H) :
    Stable (⨆ g ∈ s, U.map (right g)) := by
  intro a
  suffices (⨆ g ∈ s, U.map (right g)) ≤
      (⨆ g ∈ s, U.map (right g)).comap (left a) from fun _ hv ↦ this hv
  refine iSup₂_le fun g hg ↦ ?_
  rintro _ ⟨v,hv,rfl⟩
  rw [Submodule.mem_comap,commute]
  have he : U.map (right g) ≤ ⨆ i ∈ s, U.map (right i) :=
    (le_iSup (fun _ : g ∈ s ↦ U.map (right g)) hg).trans
      (le_iSup (fun i ↦ ⨆ _ : i ∈ s, U.map (right i)) g)
  exact he (Submodule.mem_map_of_mem (u _ _ hv))

end BMSZ.Theory.SiegelRegular
