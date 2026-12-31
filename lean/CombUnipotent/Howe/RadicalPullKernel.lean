import CombUnipotent.Howe.PositiveRadicalMap

noncomputable section
namespace BMSZ.AC.PositiveQuotient
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.Polar.Lie Analysis.RootDensity
open Analysis.Positive
open scoped ComplexConjugate

variable {X Y V G : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X} {N : HC s Y}
  {B : Analysis.Positive.Form X} {C : Analysis.Positive.Form Y}

/-- The kernel of the pulled positive form is precisely the kernel of the original map. -/
theorem pull_kernel (f : X →ₗ[ℂ] Y) (hp : ∀ y, y ≠ 0 → 0 < (C y y).re) :
    (pullForm f C).ker = f.ker := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    by_contra hfx
    have hdiag : C (f x) (f x) = 0 := by
      have h := congrArg (fun L : X →ₗ[ℂ] ℂ => L x) hx
      exact h
    have hpos := hp (f x) hfx
    rw [hdiag] at hpos
    simp at hpos
  · intro hx
    ext y
    change C (f x) (f y) = 0
    rw [hx]
    simp

end BMSZ.AC.PositiveQuotient
