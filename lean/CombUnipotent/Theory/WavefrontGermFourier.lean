import CombUnipotent.Theory.WavefrontGermLimit

/-! # Fourier inversion and the linear slice formula in the pairing of (A.1) -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

def pairing (x y : Chart V) : ℝ :=
  (LinearMap.trace ℂ V (chart.symm x * chart.symm y)).re

/-- The sign corresponds to identifying y with the functional
X ↦ i times the invariant real trace pairing. -/
def fourier (dX : Measure (Chart V)) (φ : SchwartzMap (Chart V) ℂ) (y : Chart V) : ℝ :=
  (∫ x, φ x * Complex.exp ((pairing x y : ℂ) * Complex.I) ∂dX).re

def middlePoint (hp : Isotropic C P) (y : Chart (middle C P)) : Chart V :=
  chart (hp.diagonal 0 (chart.symm y))

/-- Real vector-space Fourier inversion and the slice identity.
All quantifiers are over functions and matrices. The real Lebesgue
measures are viewed as measures on the ambient matrix space. -/
structure Fourier (hp : Isotropic C P) (ν : Measure (Vertical C P)) where
  dX : Measure (Chart V)
  dY : Measure (Chart V)
  real : ∀ᵐ x ∂dX, RealElement C (chart.symm x)
  block : ∀ᵐ y ∂dY, Block hp y
  inversion : ∀ f : Chart V → ℝ, Probe f → ∃ φ : SchwartzMap (Chart V) ℂ,
    ∀ x, RealElement C (chart.symm x) → fourier dX φ x = f x
  restriction : ∀ φ : SchwartzMap (Chart V) ℂ, ∃ ψ : SchwartzMap (Chart V) ℂ,
    Related hp ν φ ψ ∧ ∀ y, Block hp y →
      fourier dY ψ y = ∫ v, fourier dX φ (act y v) ∂ν

theorem real_act (v : Vertical C P) {x : Chart V} (h : RealElement C (chart.symm x)) :
    RealElement C (chart.symm (act x v)) := by
  rw [act,LinearEquiv.symm_apply_apply]
  have hk : Preserves C C v.k.val := ⟨rfl,rfl,v.k.prop.1.1,v.k.prop.1.2⟩
  apply (Conjugate.of_preserves hk _).realElement
  refine ⟨C.g.add_mem h.skew v.strict.1,fun w ↦ ?_⟩
  rw [LinearMap.add_apply,map_add,h.real,v.real,LinearMap.add_apply]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
