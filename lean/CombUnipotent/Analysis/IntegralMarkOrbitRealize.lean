import CombUnipotent.Analysis.IntegralMarkOrbitEmbed

/-! # All six signatures and existence of a polarized left lift -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

def Realizes (C : ClassicalSpace V) (k : Kind) : Prop :=
  C.d = ordinaryGrade k ∧ C.ε = if BMSZ.Orbit.orthogonal k then 1 else -1

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem Realizes.dual {k : Kind} (h : Realizes C k) (hd : C.IsHoweDual D) :
    Realizes D k.dual := by
  refine ⟨by rw [hd.d_eq,h.1,ordinaryGrade_dual],?_⟩
  rw [hd.ε_eq,h.2]
  cases k <;> simp [Kind.dual,BMSZ.Orbit.orthogonal]

omit [FiniteDimensional ℂ V] in
theorem Realizes.ordinary {γ : RootType} (hg : C.d = ordinaryGrade (ordinary γ))
    (he : C.ε = C.d) : Realizes C (ordinary γ) :=
  ⟨hg,by rw [he,hg]; cases γ <;> rfl⟩

theorem supplement {k : Kind} {s : Signs} (h : RowOK k s) {R : Prop}
    (use : ∀ {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T],
      ∀ P : ClassicalSpace T, Realizes P k → P.gradingSignature = s → R) : R := by
  obtain ⟨p,q⟩ := s
  cases k with
  | B | D => exact use (ClassicalSpace.orthogonal p q) ⟨rfl,rfl⟩ (orthogonal_signature p q)
  | C | M =>
    have he : p = q := h
    subst q
    exact use (symplectic p) ⟨rfl,rfl⟩ (symplectic_signature p)
  | Dstar =>
    have he : p = q := h
    subst q
    exact use (quaternionicOrthogonal p) ⟨rfl,rfl⟩ (quaternionicOrthogonal_signature p)
  | Cstar =>
    obtain ⟨hp,hq⟩ : p % 2 = 0 ∧ q % 2 = 0 := h rfl
    apply use (quaternionicSymplectic (p/2) (q/2)) ⟨rfl,rfl⟩
    rw [quaternionicSymplectic_signature]
    exact Prod.ext (by omega) (by omega)

theorem left_lift {k : Kind} (h : Realizes D k.dual) (hd : C.IsHoweDual D)
    (hx : x ∈ C.p) (hn : IsNilpotent x) (hF : Fits C x F)
    (hE : D.gradingSignature = sig E.unmark) (hu : Typed k.dual E.unmark)
    (ht : Typed k F.unmark) (hc : Descends F.unmark E.unmark) :
    ∃ f ∈ C.polarization D, C.momentLeft D f = x ∧ ker f = ker (C.momentLeft D f) := by
  apply supplement (RowOK.sub hu.signature ht.tail.signature)
  intro T _ _ _ P hP hp
  have he := hP.2.trans h.2.symm
  have hg := hP.1.trans h.1.symm
  have hr : size (C.descentGrading hx) + P.gradingSignature = D.gradingSignature := by
    rw [size_quotient hx hn hF,hp,hE]
    exact hc.cut.sign
  obtain ⟨f,hf,hx',hn'⟩ := embed hd hx P he hg hr
  exact ⟨f,hf,hx',(C.range_nondegenerate_iff D f).mp hn'⟩

end BMSZ.ClassicalSpace.PolarOrbit.Graded
