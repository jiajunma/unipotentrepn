import CombUnipotent.Analysis.IntegralThetaAction

/-! # Positive additive cycle assignments on equivariant modules -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module
open scoped Classical

universe u
variable {S H B : Type*} [CommRing S] [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B]

/-- The equivariant category is allowed to have a restricted domain.
The only cycle rules are positivity and additivity in short exact sequences.
The domain, for instance bounded coherent modules, is closed under
equivariant subquotients. -/
structure Associated (S H B : Type*) [CommRing S] [AddCommGroup B] [PartialOrder B] where
  valid : ∀ {N : Type u} [AddCommGroup N] [Module S N], (H → N →+ N) → Prop
  value : ∀ {N : Type u} [AddCommGroup N] [Module S N], (H → N →+ N) → B
  zero : ∀ {N : Type u} [AddCommGroup N] [Module S N] [Subsingleton N] (t : H → N →+ N),
    valid t ∧ value t = 0
  positive : ∀ {N : Type u} [AddCommGroup N] [Module S N] {t : H → N →+ N},
    valid t → 0 ≤ value t
  short : ∀ {L M N : Type u}
    [AddCommGroup L] [Module S L] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    {v : H → L →+ L} {w : H → M →+ M} {t : H → N →+ N}
    (j : L →ₗ[S] M) (q : M →ₗ[S] N),
    Function.Injective j → Function.Surjective q → j.range = q.ker →
    (∀ h x, j (v h x) = w h (j x)) → (∀ h y, q (w h y) = t h (q y)) →
    valid w →
    valid v ∧ valid t ∧ value w = value v + value t

namespace Associated

variable {M N : Type u} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {w : H → M →+ M} {t : H → N →+ N} {C : Associated.{u} S H B}

theorem of_surjection (hw : C.valid w) (q : M →ₗ[S] N) (ho : Function.Surjective q)
    (he : ∀ h y, q (w h y) = t h (q y)) :
    C.valid t ∧ C.value t ≤ C.value w := by
  have hs : Stable w q.ker := by
    intro h x hx
    exact LinearMap.mem_ker.mpr (by rw [he,LinearMap.mem_ker.mp hx,map_zero])
  obtain ⟨hv,ht,eq⟩ := C.short (v := hs.restrict) q.ker.subtype q
    Subtype.val_injective ho (Submodule.range_subtype _) (fun _ _ ↦ rfl) he hw
  exact ⟨ht,eq.symm ▸ le_add_of_nonneg_left (C.positive hv)⟩

omit [IsOrderedAddMonoid B] in
theorem of_inclusion (ht : C.valid t) {T : Submodule S N} (hs : Stable t T) :
    C.valid hs.restrict := by
  exact (C.short (v := hs.restrict) (t := hs.modulo) T.subtype T.mkQ
    Subtype.val_injective T.mkQ_surjective
    ((Submodule.range_subtype _).trans T.ker_mkQ.symm) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) ht).1

omit [IsOrderedAddMonoid B] in
theorem full {T : Submodule S N} (hs : Stable t T) (hT : T = ⊤) (h : C.valid t) :
    C.value t = C.value hs.restrict := by
  have : Subsingleton (N ⧸ T) := by
    have hz (x : N ⧸ T) : x = 0 := by
      obtain ⟨x,rfl⟩ := T.mkQ_surjective x
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hT.ge (by trivial))
    exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  obtain ⟨_,hz⟩ := C.zero hs.modulo
  obtain ⟨_,_,he⟩ := C.short (v := hs.restrict) (w := t) (t := hs.modulo)
    T.subtype T.mkQ Subtype.val_injective T.mkQ_surjective
    ((Submodule.range_subtype _).trans T.ker_mkQ.symm) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) h
  rw [he,hz,add_zero]

end Associated

end BMSZ.Analysis.SectionTen.Moment
