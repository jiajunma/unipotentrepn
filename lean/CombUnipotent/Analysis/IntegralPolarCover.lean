import CombUnipotent.Analysis.IntegralPolarTransitive

/-! # A source covering group and the stabilizer of a polarized point -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f g : V →ₗ[ℂ] W}

variable {H G : Type*} [Group H] [Group G]

structure Cover (G : Type*) [Group G] (D : ClassicalSpace W) where
  rep : G →* (W ≃ₗ[ℂ] W)
  compact : ∀ k, rep k ∈ D.complexK
  onto : ∀ i ∈ D.complexK, ∃ k, rep k = i
  vacuum : G →* ℂ

namespace Cover

variable (s : Cover G D) (t : Cover H C)

def stabilizer (s : Cover G D) (f : V →ₗ[ℂ] W) : Subgroup G where
  carrier := {g | ∀ v, s.rep g (f v) = f v}
  one_mem' := by intro v; rw [map_one]; rfl
  mul_mem' := by
    intro g k hg hk v
    rw [map_mul,mul_apply_eq_comp,hk,hg]
  inv_mem' := by
    intro g hg v
    rw [map_inv]
    exact (s.rep g).symm_apply_eq.mpr (hg v).symm

def Matches (s : Cover G D) (t : Cover H C) (f : V →ₗ[ℂ] W) (g : G) (k : H) :=
  ∀ v, s.rep g (f v) = f (t.rep k v)

variable {s t} {g : G} {k : H}

theorem Matches.inverse (h : s.Matches t f g k) : s.Matches t f g⁻¹ k⁻¹ := by
  intro x
  rw [map_inv,map_inv]
  apply (s.rep g).symm_apply_eq.mpr
  rw [h]
  exact congrArg f ((t.rep k).apply_symm_apply x).symm

theorem Matches.fixed (h : s.Matches t f g k) : howeAction (t.rep k,s.rep g) f = f := by
  ext x
  rw [howeAction_apply,h,LinearEquiv.apply_symm_apply]

theorem Matches.normalizes (h : s.Matches t f g k) (l : s.stabilizer f) :
    g*l.val*g⁻¹ ∈ s.stabilizer f := by
  intro x
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,h.inverse x,l.prop,h,
    map_inv]
  exact congrArg f ((t.rep k).apply_symm_apply x)

theorem stabilizer_matches (s : Cover G D) (t : Cover H C) (l : s.stabilizer f) :
    s.Matches t f l.val 1 := by
  intro x
  rw [map_one,l.prop]
  rfl

variable [FiniteDimensional ℂ V]

theorem Matches.centralizes (h : s.Matches t f g k) :
    (s.rep g).conj (C.momentRight D f) = C.momentRight D f :=
  (C.momentRight_howeAction D (t.compact k).1 (s.compact g).1 f).symm.trans
    (congrArg (C.momentRight D) h.fixed)

theorem Matches.target (h : s.Matches t f g k) :
    (t.rep k).conj (C.momentLeft D f) = C.momentLeft D f :=
  (C.momentLeft_howeAction D (t.compact k).1 (s.compact g).1 f).symm.trans
    (congrArg (C.momentLeft D) h.fixed)

open BMSZ.Analysis.SectionTen.Moment

theorem exists_match [FiniteDimensional ℂ W] (s : Cover G D) (t : Cover H C)
    {xs : DualPart} (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    (hx : HasColumns (C.momentLeft D f) xs)
    (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
    (he : (t.rep k).conj (C.momentLeft D f) = C.momentLeft D f) :
    ∃ g, s.Matches t f g k := by
  obtain ⟨i,hi,hm,_⟩ := partner hd hf h hx hy (t.compact k) he
  obtain ⟨g,rfl⟩ := s.onto i hi
  refine ⟨g,fun v ↦ ?_⟩
  have hh := DFunLike.congr_fun hm (t.rep k v)
  rwa [howeAction_apply,LinearEquiv.symm_apply_apply] at hh

end Cover

end BMSZ.ClassicalSpace.PolarOrbit
