import CombUnipotent.Analysis.IntegralCycleSupport

/-! # Selecting the unique source representative of a given target orbit -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical
universe u
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
variable (r : Reading s (C.momentRight D f) E η χ)
  (v : Vacuum s t γ w z η ν)
  (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
  (hk : ker f = ker (C.momentLeft D f)) (hn : IsNilpotent (C.momentLeft D f))
  (hg : C.d = ordinaryGrade (ordinary γ))
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type u} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}

variable {ι : Type u} [Fintype ι]
  [Algebra (Poly W) (MvPolynomial ι ℂ)] [Algebra (Poly V) (MvPolynomial ι ℂ)]
  {aa : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {bb : TargetMove (Poly W) (Poly V) H aa}
  {α : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)} {β : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)}
  {xs : DualPart} {ξ : ι → ℂ} {x : Module.End ℂ V}

open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
variable (U : PolynomialActions s t β aa bb) (c : Polarized C D xs α β)

open Graded
variable {b : Kind}

/-- Orbit list on the source of a regular descent. -/
abbrev source (D : ClassicalSpace W) (xs : DualPart) :=
  orbitRanks D (DualPart.momentDescent xs (finrank ℂ W))

def incident (C : ClassicalSpace V) (D : ClassicalSpace W)
    (β : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (x : Module.End ℂ V)
    (i : (source D xs).points) :=
  ∃ z ∈ points C D xs β x, C.momentRight D (β z) = (source D xs).matrix i

include c in
theorem incident_iff {i : (source D xs).points} (hr : Realizes C b)
    (hx : x ∈ C.p) (hc : HasColumns x xs)
    (hF : Fits C x F) (hE : Fits D ((source D xs).matrix i) E) :
    incident C D β x i ↔ Descends F.unmark E.unmark := by
  have hy := ((orbitRanks_placed D _).2 _ i.prop).1
  have hc' := (source D xs).column _ i.prop
  rw [← regular_incidence hr c.dual hx hy hc hc' c.regular hF hE
    (typed hr hx hF) (typed (hr.dual c.dual) hy hE)]
  constructor
  · rintro ⟨z,hz,he⟩
    exact ⟨β z,c.polarized z,hz.1,he⟩
  rintro ⟨f,hf,hx,hy⟩
  rw [← c.onto] at hf
  obtain ⟨z,rfl⟩ := hf
  exact ⟨z,⟨hx,hy.symm ▸ hc'⟩,hy⟩

include c in
theorem incident_unique (A : Indexed s (source D xs)) (hr : Realizes C b)
    (hx : x ∈ C.p) (hc : HasColumns x xs) (hF : Fits C x F)
    {i j : (source D xs).points} (hi : incident C D β x i) (hj : incident C D β x j) :
    i = j := by
  have h (l : (source D xs).points) (hl : incident C D β x l) :
      ∃ P, descend? F.unmark D.gradingSignature = some P ∧ SYD.point P = l.val := by
    obtain ⟨P,hP,hp⟩ := (incident_iff c hr hx hc hF (A.fits l)).mp hl
    rw [← signature_eq (A.slice l) ((source D xs).column l l.prop).nilpotent (A.fits l)] at hP
    exact ⟨P,hP,hp.trans (A.signed l)⟩
  obtain ⟨P,hP,hp⟩ := h i hi
  obtain ⟨Q,hQ,hq⟩ := h j hj
  obtain rfl := Option.some.inj (hP.symm.trans hQ)
  exact Subtype.ext (hp.symm.trans hq)

include c in
theorem incident_exists (hr : Realizes C b) (hx : x ∈ C.p) (hc : HasColumns x xs)
    (hF : Fits C x F) (hz : (points C D xs β x).Nonempty) :
    ∃ i : (source D xs).points, incident C D β x i := by
  obtain ⟨z,he,hy⟩ := hz
  have hp := C.momentRight_mem_p D c.dual _ (c.polarized z)
  obtain ⟨E,hE,_,_,_,_⟩ := classify (hr.dual c.dual) hp hy
  let i : (source D xs).points := ⟨_,orbitRanks_fits hp hy hE⟩
  have he' := orbitRanks_placed D (DualPart.momentDescent xs (finrank ℂ W))
  have hm := (he'.compare i.prop hp hy.nilpotent hE).mp rfl
  have ht := (same_iff hp (he'.2 _ i.prop).1 hy.nilpotent
    ((source D xs).column i i.prop).nilpotent).mpr hm
  have hE' : Fits D ((source D xs).matrix i) E := fun n a ha ↦ (hE n a ha).trans (ht n a ha)
  refine ⟨i,(incident_iff c hr hx hc hF hE').mpr ?_⟩
  subst x
  exact signed_descent c.dual (c.polarized z)
    (full_image c.dual c.regular hc (fun n ↦ (hy n).le)) hE hF

end BMSZ.Analysis.SectionTen.Moment.Cycle
