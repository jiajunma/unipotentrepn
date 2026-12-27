import CombUnipotent.Theory.GoodCharacterApplication

/-! # The degree-one filtration and its actual graded action -/

noncomputable section

namespace BMSZ.Theory.GoodOrigin
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD

variable (V X : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]

/-- The filtration on a space with zero Lie action. The degree
convention for layers starts with the zero subspace. -/
def layers : Layers V X where
  space n := if n = 0 then ⊥ else ⊤
  start := rfl
  mono := by
    rintro (_|a) (_|b) h
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  act _ := 0
  step _ _ _ _ := Submodule.mem_top
  bracket _ _ _ _ _ := Submodule.mem_top

def projection : (layers V X).sections →ₗ[ℂ] X where
  toFun z := z.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem kernel : (projection V X).ker = (layers V X).lower := by
  apply le_antisymm
  · intro z hz
    rintro (_|n)
    · exact hz
    · exact Submodule.mem_top
  · intro z hz
    exact hz 0

theorem onto : Function.Surjective (projection V X) := by
  intro x
  refine ⟨⟨fun n ↦ if n = 1 then x else 0,?_,2,?_⟩,rfl⟩
  · rintro (_|n)
    · exact Submodule.zero_mem _
    · exact Submodule.mem_top
  · intro n h
    exact ite_eq_right (by omega)

def identification : (layers V X).Gr ≃ₗ[ℂ] X :=
  (Submodule.quotEquivOfEq _ _ (kernel V X).symm).trans
    ((projection V X).quotKerEquivOfSurjective (onto V X))

theorem evaluate (z : (layers V X).sections) :
    identification V X ((layers V X).lower.mkQ z) = z.val 1 := rfl

theorem tower : IsScalarTower ℂ (Poly V) (layers V X).Gr :=
  IsScalarTower.of_algebraMap_smul fun c x ↦ by
    rw [Layers.smul_eq,AlgHom.commutes]
    rfl

theorem finite [FiniteDimensional ℂ X] : Module.Finite (Poly V) (layers V X).Gr := by
  have := tower V X
  have := Module.Finite.of_surjective (identification V X).symm.toLinearMap
    (identification V X).symm.surjective
  exact Module.Finite.of_restrictScalars_finite ℂ _ _

theorem symbol (a : Coordinate V) (z : (layers V X).Gr) :
    (layers V X).symbol a z = 0 := by
  obtain ⟨u,rfl⟩ := (layers V X).lower.mkQ_surjective z
  apply (identification V X).injective
  rw [Layers.symbol_mk,evaluate,map_zero]
  rfl

end BMSZ.Theory.GoodOrigin
