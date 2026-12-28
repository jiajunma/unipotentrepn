import CombUnipotent.Theory.WavefrontCanonical

/-! # Every open multiplicity under a change of realization -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

open Symplectic

variable {A : InductionStep.ClassicalGroup} (d : A.CoverData) (xs : DualPart)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  (π : A.G →* (X →L[ℂ] X)) (v : SYD.Cycle)

/-- A second realization may differ by any quadratic character.
Its filtration is arbitrary and need not come from the intertwiner. -/
def ReadsAll : Prop :=
  ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [T2Space Y] [ContinuousSMul ℂ Y] (τ : A.G →* (Y →L[ℂ] Y))
    (χ : UnitaryCharacter A.G), (∀ g, χ.val g * χ.val g = 1) →
    ∀ e : X ≃L[ℂ] Y, (∀ g x, e (π g x) = χ.val g • τ g (e x)) →
    ∀ F : Layers A.V Y, Layers.Good (A.native.paths d.finite) A.native.K.subtype τ F →
      (orbitRanks A.space xs).reads F.Gr v

variable {xs π v}

theorem reads_all (h : (Weak.actual d xs).has π v) : ReadsAll d xs π v :=
  fun τ χ hχ e he _ f ↦ read_twisted (τ := τ) d xs h χ hχ e he f

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [T2Space Y]
  [ContinuousSMul ℂ Y] {τ : A.G →* (Y →L[ℂ] Y)} {F : Layers A.V Y}
  (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype τ F)
  (r : ReadsAll d xs π v)

include f r

theorem ReadsAll.equiv (e : X ≃L[ℂ] Y) (he : ∀ g x, e (π g x) = τ g (e x)) :
    (orbitRanks A.space xs).reads F.Gr v :=
  r τ (.trivial A.G) (fun _ ↦ one_mul _) e
    (fun g x ↦ (he g x).trans (one_smul ℂ _).symm) F f

theorem ReadsAll.determinant (δ : Bool) (e : X ≃L[ℂ] Y)
    (he : ∀ g x, e (π g x) = choice A δ g • τ g (e x)) :
    (orbitRanks A.space xs).reads F.Gr v :=
  r τ (Weak.unit A δ) (choice_square A δ) e he F f

theorem ReadsAll.open_points (δ : Bool) (e : X ≃L[ℂ] Y)
    (he : ∀ g x, e (π g x) = choice A δ g • τ g (e x))
    {j} (hj : j ∈ (orbitRanks A.space xs).points) :
    v j = Weak.multiplicity (orbitRanks A.space xs) F.Gr j ∧
    (Moment.point ((orbitRanks A.space xs).matrix j) ∈ Module.support (Poly A.V) F.Gr ↔
      0 < v j) := by
  have := f.good
  have h := ReadsAll.determinant d f r δ e he
  exact ⟨read_coefficient (orbitRanks A.space xs) F.Gr h hj,
    open_support (orbitRanks A.space xs) F.Gr h hj⟩

end WavefrontRow
end BMSZ.Theory
