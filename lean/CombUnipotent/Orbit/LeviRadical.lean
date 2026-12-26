import CombUnipotent.Orbit.LeviDiagonal

/-! # The strictly upper triangular blocks in a classical parabolic -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T S : Module.End ℂ V} {xs bs : DualPart}

namespace Levi

/-- The matrices strictly lowering the isotropic filtration. -/
def strict (C : ClassicalSpace V) (P : Submodule ℂ V) : Submodule ℂ (Module.End ℂ V) where
  carrier := {X | X ∈ C.g ∧ (∀ x ∈ P, X x = 0) ∧ ∀ x ∈ C.B.orthogonal P, X x ∈ P}
  zero_mem' := ⟨C.g.zero_mem,fun _ _ ↦ rfl,fun _ _ ↦ P.zero_mem⟩
  add_mem' := by
    rintro X Y ⟨hx,ha,hb⟩ ⟨hy,hc,hd⟩
    exact ⟨C.g.add_mem hx hy,fun x h ↦ by rw [LinearMap.add_apply,ha x h,hc x h,add_zero],
      fun x h ↦ P.add_mem (hb x h) (hd x h)⟩
  smul_mem' := by
    rintro a X ⟨hx,ha,hb⟩
    exact ⟨C.g.smul_mem a hx,fun x h ↦ by rw [LinearMap.smul_apply,ha x h,smul_zero],
      fun x h ↦ P.smul_mem a (hb x h)⟩

theorem strict_range (ht : T ∈ strict C P) (x : V) : T x ∈ C.B.orthogonal P := by
  intro y hy
  have := ht.1 y x
  rwa [ht.2.1 y hy,map_zero,LinearMap.zero_apply,zero_add] at this

theorem strict_cube (ht : T ∈ strict C P) : T^3 = 0 := by
  ext x
  change T (T (T x)) = 0
  exact ht.2.1 _ (ht.2.2 _ (strict_range ht x))

theorem fibre_iff (ht : T ∈ C.g) : S ∈ fibre C P T ↔ S - T ∈ strict C P := by
  constructor
  · rintro ⟨hs,h⟩
    exact ⟨C.g.sub_mem hs ht,fun x hx ↦ sub_eq_zero.mpr (h.first x hx),h.second⟩
  · rintro ⟨hs,h₁,h₂⟩
    exact ⟨by simpa using C.g.add_mem hs ht,fun x hx ↦ sub_eq_zero.mp (h₁ x hx),h₂⟩

theorem fibre_translate (ht : T ∈ C.g) :
    fibre C P T = {S | ∃ X ∈ strict C P, S = T + X} := by
  ext S
  rw [fibre_iff ht]
  exact ⟨fun h ↦ ⟨S-T,h,by abel⟩,fun ⟨X,h,hx⟩ ↦ by simpa [hx] using h⟩

end Levi

namespace Isotropic
open Levi

variable [FiniteDimensional ℂ V] (hp : Isotropic C P)

theorem diagonal_fibre (ht : T ∈ C.g) (hi : ∀ x ∈ P, T x ∈ P) :
    T ∈ fibre C P (hp.diagonal (T.restrict hi) (hp.mid ht hi)) := by
  refine ⟨ht,fun x hx ↦ (hp.diagonal_left (T.restrict hi) (hp.mid ht hi) ⟨x,hx⟩).symm,fun x hx ↦ ?_⟩
  obtain ⟨u,v,rfl⟩ := hp.split_perp hx
  rw [map_add,map_add,diagonal_left,diagonal_middle]
  change T u + T v - (T u + _) ∈ P
  rw [add_sub_add_left_eq_sub]
  exact hp.mid_mod ht hi v

theorem locus_iff :
    T ∈ locus C P xs bs ↔
      ∃ (A : Module.End ℂ P) (N : Module.End ℂ (middle C P)), HasColumns A bs ∧
        N ∈ hp.adapted.space.g ∧ HasColumns N xs ∧
        ∃ X ∈ strict C P, T = hp.diagonal A N + X := by
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨_,_,h.block,hp.mid_skew ht h.invariant,hp.mid_columns ht h,?_⟩
    have hm := hp.diagonal_fibre ht h.invariant
    rw [fibre_translate (hp.diagonal_skew _ (hp.mid_skew ht h.invariant))] at hm
    exact hm
  rintro ⟨A,N,hb,hn,hx,h⟩
  exact fibre_le (show hp.diagonal A N ∈ locus C P xs bs from
    ⟨hp.diagonal_skew A hn,hp.diagonal_flag A hn hx hb⟩)
    ((fibre_translate (P := P) (hp.diagonal_skew A hn)).symm ▸ h)

end Isotropic
end BMSZ.Orbit
