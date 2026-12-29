import CombUnipotent.AC.ReesAxis

/-! # The image of the other parameter and the common correction
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (s t : End R M)

theorem range_product :
  t.range.map s = (s * t).range := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨t z, ⟨z, rfl⟩, rfl⟩

theorem origin_swap (h : Commute s t) (U V : Submodule R M) :
    atOrigin t s U V ↔ atOrigin s t U V := by
  unfold atOrigin
  rw [sup_comm t.range s.range, inf_comm t.range s.range, h.eq]

theorem additive_swap (h : Commute s t) {G : Type*} [AddCommGroup G]
    {c : Submodule R M → Submodule R M → G} (a : additiveOn s t c) :
    additiveOn t s c :=
  ⟨fun U V W hu ↦ a.1 U V W ((origin_swap s t h U W).mp hu),
    fun U V X Y hu hx ↦ a.2 U V X Y ((origin_swap s t h U V).mp hu)
      ((origin_swap s t h X Y).mp hx)⟩

end BMSZ.AC.Rees
