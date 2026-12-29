import CombUnipotent.Homogeneous.GoodLift

/-! # The covered character of the initial admissible line -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
  {O : OrbitRanks V xs} {b : Analysis.Kind} {η : G →* ℂ}
  {t : Cover G C} {x : Module.End ℂ V}
  [FiniteDimensional ℂ V]

open Stabilizer Stabilizer.SquareRoot
open Analysis.Symplectic

variable (hb : Realizes C b)
  (hz : Analysis.RootDensity.Valid b C.gradingSignature.1 C.gradingSignature.2)
  (h : finrank ℂ V ≤ 1)

theorem initial_character {x : Module.End ℂ V} {g : group C b}
    (hg : Central C x ((dataCover C b).rep g)) :
    unvacuum (dataCover C b) x 1 g = SquareRoot.root C b g := by
  apply mul_left_cancel₀ (char_nonzero (dataCover C b).vacuum g)
  rw [unvacuum_at _ hg,MonoidHom.one_apply,dataCover_vacuum]

include h hz

theorem initial_square (g : group C b) : SquareRoot.root C b g ^ 2 = 1 := by
  by_cases he : b = .M
  · subst b
    change C.gradingSignature.1 = C.gradingSignature.2 at hz
    have he := C.gradingSignature_sum
    have hz' : finrank ℂ V = 0 := by omega
    have := Module.finrank_zero_iff.mp hz'
    rw [SquareRoot.square C .M rfl]
    change gradeDet C ((dataCover C .M).rep g) 1 = 1
    exact grade_kernel (LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _)
  rw [SquareRoot.trivial C b he,MonoidHom.one_apply,one_pow]

theorem initial_admissible (x : Module.End ℂ V) :
    SquareCondition (dataCover C b) x (unvacuum (dataCover C b) x 1) := by
  intro p hp k hk
  have ht : tr (ad p) (central C x) = 0 := by
    rw [tiny_central h]
    exact trace_compact hp.1
  have hy (z : ℂ) : unvacuum (dataCover C b) x 1 (k z) ^ 2 = 1 := by
    rw [initial_character (hk.central z),initial_square hz h]
  simp only [hy,ht]
  exact hasDerivAt_const _ _

def initialDatum (x : Module.End ℂ V) : Cycle.Datum (dataCover C b) x where
  twist := 1
  polynomial := ⟨1,fun g ↦ by rw [MonoidHom.one_apply,map_one]⟩
  square := initial_admissible hz h x

end BMSZ.Homogeneous
