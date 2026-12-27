import CombUnipotent.Analysis.SymplecticGeneralLift

/-! # Unitary character twists in both strict tests -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

variable {G E V : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [ContinuousSMul ℂ E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {n : ℕ} {α : Type*} {t : G → Coord n} {d : RadialPolynomial.Geometry t α}
  {Ξ : Coord n → ℝ} {c μ ν N : ℝ}

structure UnitaryCharacter (G : Type*) [Group G] [TopologicalSpace G] where
  val : G →* ℂ
  cont : Continuous val
  unit : ∀ g, ‖val g‖ = 1

namespace UnitaryCharacter
variable (χ : UnitaryCharacter G)

def trivial (G : Type*) [Group G] [TopologicalSpace G] : UnitaryCharacter G :=
  ⟨1,continuous_const,fun _ ↦ norm_one⟩

variable (π : G →* (E →L[ℂ] E)) (J : Pairing E V)

def twist : G →* (E →L[ℂ] E) where
  toFun g := χ.val g • π g
  map_one' := by rw [map_one,map_one,one_smul]
  map_mul' g h := by
    ext1 x
    change χ.val (g*h) • π (g*h) x = χ.val g • π g (χ.val h • π h x)
    rw [map_mul,map_mul,map_smul,mul_smul]
    rfl

theorem trivial_twist : (trivial G).twist π = π := by
  apply MonoidHom.ext
  intro g
  exact one_smul ℂ _

theorem strong (hp : ∀ x, Continuous fun g ↦ π g x) (x) :
    Continuous fun g ↦ χ.twist π g x :=
  χ.cont.smul (hp x)

omit [TopologicalSpace V] in
theorem norm_eq (g : G) (x : E) (y : V) :
    ‖J (χ.twist π g x) y‖ = ‖J (π g x) y‖ := by
  change ‖J (χ.val g • π g x) y‖ = _
  rw [map_smul,LinearMap.smul_apply,norm_smul,χ.unit,one_mul]

theorem bounded : Bounded d c μ Ξ (χ.twist π) J ↔ Bounded d c μ Ξ π J := by
  simp only [Bounded,χ.norm_eq]

theorem convergent :
    Convergent d c ν N Ξ (χ.twist π) J ↔ Convergent d c ν N Ξ π J := by
  simp only [Convergent,χ.bounded]

end UnitaryCharacter

end BMSZ.Analysis.Symplectic
