import CombUnipotent.Analysis.IntegralMarkOrbitRealize

/-! # Exact two-moment incidence and signed descent -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open SectionTen.Moment

omit [FiniteDimensional ℂ W] in
theorem turn (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (hi : h ∈ D.complexK) :
    ∃ f' ∈ C.polarization D, C.momentLeft D f' = C.momentLeft D f ∧
      C.momentRight D f' = h.conj (C.momentRight D f) ∧ ker f' = ker (C.momentLeft D f') := by
  let l := howeAction ((1 : V ≃ₗ[ℂ] V),h) f
  obtain ⟨hi₁,hi₂⟩ := D.mem_complexK.mp hi
  have h₁ : C.momentLeft D l = C.momentLeft D f :=
    C.momentLeft_howeAction D C.isometryGroup.one_mem hi₁ f
  refine ⟨l,(C.mem_polarization_iff D hd l).mpr ?_,h₁,
    C.momentRight_howeAction D C.isometryGroup.one_mem hi₁ f,?_⟩
  · intro v
    change D.S (h (f v)) = -h (f (C.S v))
    rw [hi₂,(C.mem_polarization_iff D hd _).mp hf,map_neg]
  rw [h₁,← hk]
  ext v
  change h (f v) = 0 ↔ f v = 0
  rw [← map_zero h,h.injective.eq_iff,map_zero]

variable {k : Kind} {xs : DualPart}

/-- The matching map exists for the two *specified* matrices. No regularity
assumption is needed when nondegeneracy of the image is explicitly required. -/
theorem incidence (h : Realizes C k) (hd : C.IsHoweDual D)
    (hx : x ∈ C.p) (hy : y ∈ D.p) (hn : IsNilpotent x) (hm : IsNilpotent y)
    (hF : Fits C x F) (hE : Fits D y E)
    (ht : Typed k F.unmark) (hu : Typed k.dual E.unmark) :
    (∃ f ∈ C.polarization D, C.momentLeft D f = x ∧ C.momentRight D f = y ∧
      ker f = ker (C.momentLeft D f)) ↔ Descends F.unmark E.unmark := by
  constructor
  · rintro ⟨f,hf,rfl,rfl,hk⟩
    exact signed_descent hd hf hk hE hF
  intro hc
  have hs := signature_eq hy hm hE
  obtain ⟨f,hf,rfl,hk⟩ := left_lift (h.dual hd) hd hx hn hF hs hu ht hc
  have h' := source_fit hd hf hk hn hF hs hc
  obtain ⟨i,hi,hr⟩ := (orbit_iff (C.momentRight_mem_p D hd _ hf) hy
    ((C.isNilpotent_momentLeft_iff D _).mp hn) hm h' hE).mp rfl
  obtain ⟨l,hl,hl₁,hl₂,hk'⟩ := turn hd hf hk hi
  exact ⟨l,hl,hl₁,hl₂.trans hr,hk'⟩

/-- Regular descent forces nondegeneracy of *every* matching map. -/
theorem regular_incidence (hr : Realizes C k) (hd : C.IsHoweDual D)
    (hx : x ∈ C.p) (hy : y ∈ D.p) (hc : HasColumns x xs)
    (hc' : HasColumns y (DualPart.momentDescent xs (finrank ℂ W)))
    (h : DualPart.RegularDescent xs (finrank ℂ W)) (hF : Fits C x F) (hE : Fits D y E)
    (ht : Typed k F.unmark) (hu : Typed k.dual E.unmark) :
    (∃ f ∈ C.polarization D, C.momentLeft D f = x ∧ C.momentRight D f = y) ↔
      Descends F.unmark E.unmark := by
  rw [← incidence hr hd hx hy hc.nilpotent hc'.nilpotent hF hE ht hu]
  constructor
  · rintro ⟨f,hf,rfl,rfl⟩
    exact ⟨f,hf,rfl,rfl,full_image hd h hc (fun i ↦ (hc' i).le)⟩
  rintro ⟨f,hf,h₁,h₂,_⟩
  exact ⟨f,hf,h₁,h₂⟩

end BMSZ.ClassicalSpace.PolarOrbit.Graded
