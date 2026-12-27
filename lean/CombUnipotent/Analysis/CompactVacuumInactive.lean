import CombUnipotent.Analysis.CompactVacuumGeneration

/-! # Only one reflection sign per nonempty real grade is needed -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {G H : Type*} [Group G] [Group H]
  {S T : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {A : Defining S t} {X : Defining T r}


namespace Fock
open Inactive

/-- Splitting on one reflection for each nonempty real grade. -/
def Components (A : Defining S t) (f : H → ℂ) : Prop :=
  A.space.ε = 1 → ∀ (u : ℂ), u = 1 ∨ u = -1 →
    (∃ x, RealUnit A.space u x) →
      ∃ y, RealUnit A.space u y ∧ ∃ k ∈ Kernel.compact A.data.rep,
        (∀ v, (A.data.rep k).val v = phaseLine A.space y (-1) v) ∧ f k = 1

theorem inactive (hd : A.space.d = 1) (hs : Function.Surjective A.data.rep)
    (hi : Function.Injective A.data.rep)
    (f : H → ℂ) (hm : Mult A f) (hc : Components A f)
    (hsq : ∀ k ∈ Kernel.compact A.data.rep, f k ^ 2 = 1)
    {k} (hk : k ∈ Kernel.compact A.data.rep) : f k = 1 := by
  let Q (a : A.space.realGroup) := ∀ l, A.data.rep l = a → f l = 1
  have h : Q (A.data.rep k) := by
    apply generate hd Q _ _ _ _ hk
    · intro a ha l hl
      obtain ⟨g,rfl⟩ := hs a
      rw [hi (hl.trans (map_mul _ g g).symm),hm g ha g ha,← sq,hsq g ha]
    · intro he u hu x hx r hr h l hl
      obtain ⟨y,hy,z,hz,hw,hf⟩ := hc he u hu ⟨x,hx⟩
      obtain ⟨a,ha,hxy⟩ := hx.rotate hy hd (sign_real hu)
      obtain ⟨v,rfl⟩ := hs a
      have heq : v * l = z * v := hi (by
        rw [map_mul,map_mul,hl]
        exact commute_reflection (A.data.rep v) ha hxy r (A.data.rep z) h hw)
      have hl' : l ∈ Kernel.compact A.data.rep := by
        change (A.data.rep l).val ∈ A.space.compactGroup
        rwa [hl]
      have hn : f v ≠ 0 := by
        intro hv
        have h' := hsq v ha
        rw [hv,zero_pow (by decide : (2:ℕ) ≠ 0)] at h'
        exact zero_ne_one h'
      apply mul_left_cancel₀ hn
      rw [← hm v ha l hl',heq,hm z hz v ha,hf,one_mul,mul_one]
    intro r hr a ha hq hq' l hl
    obtain ⟨u,rfl⟩ := hs r
    have h := hq' (u*l) (by rw [map_mul,hl])
    have hl' : l ∈ Kernel.compact A.data.rep := by
      change (A.data.rep l).val ∈ A.space.compactGroup
      rwa [hl]
    rwa [hm _ hr _ hl',hq u rfl,one_mul] at h
  exact h k rfl

end Fock
end BMSZ.Analysis.Symplectic.Two
