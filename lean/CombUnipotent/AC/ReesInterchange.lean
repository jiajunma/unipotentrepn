import CombUnipotent.AC.ReesDifference

/-! # The interchange formula including torsion at the origin
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (s t : End R M)

theorem correction [IsNoetherian R M] (h : Commute s t)
    (hs : Function.Injective s) {G : Type*} [AddCommGroup G]
    {c : Submodule R M → Submodule R M → G} (a : additiveOn s t c) :
    c (denominator s t) ⊤ =
      c (s.range ⊔ t.range) ⊤ - c (s * t).range (s.range ⊓ t.range) := by
  obtain ⟨n, hu, hd⟩ := cuts_end s t.range (range_stable s t h)
  have hsub : (s * t).range ≤ s.range ⊓ t.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨t x, rfl⟩, range_stable s t h _ ⟨x, rfl⟩⟩
  have ho : atOrigin s t (s * t).range (s * t).range :=
    ⟨le_rfl, Or.inr ⟨le_rfl, hsub⟩⟩
  have hz : c (s * t).range (s * t).range = 0 :=
    left_eq_add.mp (a.1 _ _ _ ho le_rfl le_rfl)
  have e := difference s t h hs a n
  rw [hu, hd, range_product, hz, sub_zero] at e
  exact e

/-- The two torsion-free reductions have the same additive class. -/
theorem iterated_specialization : IteratedSpecialization R M := by
  intro hN s t h hs ht G _ c a
  have e := correction s t h hs a
  have e' := correction t s h.symm ht (additive_swap s t h a)
  rw [sup_comm t.range s.range, inf_comm t.range s.range, ← h.eq] at e'
  exact ⟨e, e.trans e'.symm⟩

end BMSZ.AC.Rees
