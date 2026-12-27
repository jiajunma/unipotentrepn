import CombUnipotent.Analysis.CompactVacuumCoordinates

/-! # The determinant-minus component needs no choice of a metaplectic phase -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}


namespace Fock
open Inactive

theorem full_mul (a b : C.realGroup) : full (a*b) = full a * full b :=
  map_mul LinearMap.det a.val.toLinearMap b.val.toLinearMap

theorem reflection_squared (r : C.realGroup) {x : V} (hx : C.h x x = 1)
    (he : ∀ v, r.val v = phaseLine C x (-1) v) : r * r = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change r.val (r.val v) = v
  rw [he,he,phaseLine_apply C _ _ (phaseLine _ _ _ _),phaseLine_apply_h hx,phaseLine_apply]
  module

theorem odd_involution [FiniteDimensional ℂ V] (hd : C.d = 1)
    (k : C.realGroup) (hk : k.val ∈ C.compactGroup) (h : full k ≠ 1) :
    ∃ r : C.realGroup, r.val ∈ C.compactGroup ∧ r * r = 1 ∧ full r = -1 := by
  by_contra! hn
  apply h
  apply generate hd (fun a ↦ full a = 1) _ _ _ k hk
  · intro a _
    rw [full_mul,full_square]
  · intro _ _ _ x hx r hr h'
    exact (mul_self_eq_one_iff.mp (full_square r)).resolve_right
      (hn r hr (reflection_squared r hx.unit h'))
  intro r _ a _ hr ha
  simpa only [full_mul,hr,one_mul] using ha

variable {G H : Type*} [Group G] [Group H]
  {S T : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {A : Defining S t} {X : Defining T r}


theorem extend_from_even (p : Standard A) (f : H → ℂ) (hf : f 1 = 1) (hm : Mult A f)
    (he : ∀ k ∈ Kernel.compact A.data.rep, full (A.data.rep k) = 1 → f k ^ 2 = 1)
    {k} (hk : k ∈ Kernel.compact A.data.rep) (hn : full (A.data.rep k) ≠ 1) :
    f k ^ 2 = 1 := by
  have hu : ¬ unitaryGrade S.kind := fun e ↦ hn (full_active _ hk (p.line.phase e))
  have hi := p.faithful (fun e ↦ hu (.inr (.inl e)))
  obtain ⟨r,hr,hs,hd⟩ := odd_involution (inactive_phase p.matched hu) _ hk hn
  obtain ⟨l,rfl⟩ := p.onto r
  have hl : l ∈ Kernel.compact A.data.rep := hr
  have hl' : l*l = 1 := hi (by rw [map_mul,hs,map_one])
  have hh : f l ^ 2 = 1 := by rw [sq,← hm l hl l hl,hl',hf]
  have hk' : full (A.data.rep (k*l)) = 1 := by
    rw [map_mul,full_mul,hd,(mul_self_eq_one_iff.mp (full_square _)).resolve_left hn]
    simp
  have he' := he (k*l) ((Kernel.compact _).mul_mem hk hl) hk'
  rwa [hm _ hk _ hl,mul_pow,hh,mul_one] at he'

end Fock
end BMSZ.Analysis.Symplectic.Two
