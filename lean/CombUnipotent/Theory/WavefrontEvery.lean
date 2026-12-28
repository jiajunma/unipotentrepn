import CombUnipotent.Theory.WavefrontReadings
import CombUnipotent.Analysis.IntegralTenActualTransfer

/-! # The weak cycle on arbitrary good filtrations after a change of picture -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

open Symplectic

attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open

variable {A : InductionStep.ClassicalGroup} (d : A.CoverData) (xs : DualPart)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {π : A.G →* (X →L[ℂ] X)} {v : SYD.Cycle} {w : ILS.MarkedCycle}

theorem marked (h : (Weak.actual d xs).has π v) :
    ∃ w, (assignment d xs).has π w ∧ MYD.forget w = v := by
  obtain ⟨t,w,e,hw,rfl⟩ := h
  have ht : t = π := MonoidHom.ext (congrFun e)
  exact ⟨w,ht ▸ hw,rfl⟩

theorem read_marked (h : (assignment d xs).has π w)
    {F : Layers A.V X} (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype π F) :
    (orbitRanks A.space xs).reads F.Gr (MYD.forget w) := by
  have := h.2.1.group
  have := h.2.1.poly
  have := h.2.1.separated
  have := Moment.separating (X := X)
  exact PolynomialImage.weak_read f (Weak.real_shared d)
    (A.native.paths_linear d.finite) (Weak.adjoint d h.1)
    ((index A xs).forgets (shared_normal _)) h.2

theorem read (h : (Weak.actual d xs).has π v)
    {F : Layers A.V X} (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype π F) :
    (orbitRanks A.space xs).reads F.Gr v := by
  obtain ⟨w,hw,rfl⟩ := marked d xs h
  exact read_marked d xs hw f

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [T2Space Y]
  {τ : A.G →* (Y →L[ℂ] Y)}

theorem transfer (h : (Weak.actual d xs).has π v)
    (e : X ≃L[ℂ] Y) (he : ∀ g x, e (π g x) = τ g (e x)) :
    (Weak.actual d xs).has τ v := by
  obtain ⟨w,hw,rfl⟩ := marked d xs h
  have := hw.2.1.group
  exact Weak.forgets d xs (InductionStep.Associated.via hw e he)

/-- An arbitrary quadratic twist has unchanged multiplicities, even if
the chosen equivariant change of picture is not unitary. -/
theorem read_twisted [ContinuousSMul ℂ Y] (h : (Weak.actual d xs).has π v)
    (χ : UnitaryCharacter A.G) (hχ : ∀ g, χ.val g * χ.val g = 1)
    (e : X ≃L[ℂ] Y) (he : ∀ g x, e (π g x) = χ.val g • τ g (e x))
    {F : Layers A.V Y} (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype τ F) :
    (orbitRanks A.space xs).reads F.Gr v := by
  have hp : (A.native.paths d.finite).Doubles := fun i t ↦
    ((A.native.axes d.finite).axis i).add t t
  exact read d xs (transfer (τ := χ.twist τ) d xs h e he) (f.character hp χ.val hχ)

end WavefrontRow
end BMSZ.Theory
