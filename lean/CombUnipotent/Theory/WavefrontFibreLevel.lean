import CombUnipotent.Theory.WavefrontFibreLift

/-! # The two possible kernel levels of an inducing flag -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}

structure AtLevel (C : ClassicalSpace V) (P : Submodule ℂ V) (T : Module.End ℂ V)
    (i : ℕ) : Prop where
  sub : P ≤ level T i
  iso : ∀ x y, (T^i) x ∈ P → (T^i) y ∈ P → C.B ((T^i) x) y = 0

variable (hp : Isotropic C P)

theorem at_zero (hN : RealElement hp.adapted.space N) (ht : T ∈ hp.realInductionSet N) :
    AtLevel C P T 0 := by
  obtain ⟨A,hA,ht⟩ := ht
  obtain ⟨_,e⟩ := (show RealOrbit hp.adapted.space N A from hA)
  obtain ⟨_,hk,_⟩ := (hp.realTranslate_iff (e.realElement hN)).mp ht
  refine ⟨?_,fun x y hx hy ↦ hp.null x hx y hy⟩
  rw [level_zero]
  exact fun x hx ↦ mem_ker.mpr (hk x hx)

theorem at_one (hN : RealElement hp.adapted.space N) (ht : T ∈ hp.realInductionSet N)
    (hd : finrank ℂ (ker T) = finrank ℂ (ker N)) : AtLevel C P T 1 := by
  have h₀ := (at_zero hp hN ht).sub
  rw [level_zero] at h₀
  obtain ⟨A,hA,ht⟩ := ht
  have he : RealOrbit hp.adapted.space N A := hA
  obtain ⟨f,hf⟩ := hA
  have hd' : finrank ℂ (ker T) = finrank ℂ (ker A) := by
    have h := he.ranks 1
    rw [powerRank,powerRank,pow_one,pow_one] at h
    have := A.finrank_range_add_finrank_ker
    have := N.finrank_range_add_finrank_ker
    omega
  have h := middle_onto hp (hf.realElement hN) ht hd'
  refine ⟨by rw [level_one]; exact le_inf h₀ (h.trans map_le_range),?_⟩
  intro x y hx hy
  rw [pow_one] at hx hy ⊢
  obtain ⟨v,hv,hve⟩ := h hy
  have hz := ((hp.realTranslate_iff (hf.realElement hN)).mp ht).1.skew x (y-v)
  rw [map_sub T,hve,sub_self,map_zero,add_zero,map_sub,hv _ hx,sub_zero] at hz
  exact hz

end BMSZ.Theory.WavefrontRow.Incidence
