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

/-- For a Hermitian pairing the left kernel is the right orthogonal to the full space. -/
theorem ker_orthogonal (he : ∀ x y, conj (B y x) = B x y) :
    B.ker = (⊤ : Submodule ℂ X).orthogonalBilin B := by
  ext x
  constructor
  · intro hx
    have hx' : B x = 0 := LinearMap.mem_ker.mp hx
    rw [Submodule.mem_orthogonalBilin]
    intro y hy
    have hxy : B x y = 0 := by
      rw [hx']
      simp
    calc
      B y x = conj (B x y) := (he y x).symm
      _ = 0 := by simp [hxy]
  · intro hx
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro y
    change B x y = 0
    have hy : B y x = 0 :=
      (Submodule.mem_orthogonalBilin.mp hx) y (by simp)
    calc
      B x y = conj (B y x) := (he x y).symm
      _ = 0 := by simp [hy]

end BMSZ.AC.PositiveQuotient
