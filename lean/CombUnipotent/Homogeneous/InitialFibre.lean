import CombUnipotent.Homogeneous.InitialRows

/-! # The determinant, genuine and trivial actions at the origin -/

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

open Orbit.MYD _root_.ILS

variable {Y : SYD} {i : (orbitRanks C xs).points}

open InductionStep _root_.ACResult

include h in
theorem initial_zero (i : (orbitRanks C xs).points) :
    (orbitRanks C xs).matrix i = 0 := by
  obtain ⟨n,hn⟩ := ((orbitRanks C xs).column i i.prop).nilpotent
  obtain ⟨c,hc⟩ := tiny_scalar h ((orbitRanks C xs).matrix i)
  change _ = c • (1 : Module.End ℂ V) at hc
  rw [hc,smul_pow,one_pow] at hn
  rw [hc]
  by_cases he : c = 0
  · rw [he,zero_smul]
  rw [(smul_eq_zero.mp hn).resolve_left (pow_ne_zero _ he),smul_zero]

include h in
theorem initial_stabilizer (i : (orbitRanks C xs).points) (g : G) :
    Central C ((orbitRanks C xs).matrix i) (s.rep g) := by
  rw [initial_zero h i]
  constructor
  · intro y
    simp only [ClassicalSpace.S,LinearMap.smul_apply,map_smul,(s.compact g).2 y]
  intro y
  simp

include hb in
omit [FiniteDimensional ℂ V] in
theorem initial_orthogonal (he : b = .B) : C.d = 1 ∧ C.ε = 1 := by
  subst b
  exact hb

def startingDatum (i : (orbitRanks C xs).points) :
    Cycle.Datum (dataCover C b) ((orbitRanks C xs).matrix i) :=
  if he : b = .B ∧ C.gradingSignature.1 = 0 then
    twistDatum (initial_orthogonal hb he.1).1 1 1 (initialDatum hz h _)
  else initialDatum hz h _

theorem startingDatum_action (i : (orbitRanks C xs).points) (g : group C b) :
    (startingDatum hb hz h i).action g =
      if b = .B ∧ C.gradingSignature.1 = 0 then
        LinearMap.det ((dataCover C b).rep g).toLinearMap
      else SquareRoot.root C b g := by
  have hc := initial_stabilizer (s := dataCover C b) h i g
  have ha : (initialDatum hz h ((orbitRanks C xs).matrix i)).action g =
      SquareRoot.root C b g := initial_character hc
  rw [startingDatum]
  split
  next he =>
    rw [twistDatum_det _ _ hc,ha,SquareRoot.trivial _ _ (by rw [he.1]; decide),
      MonoidHom.one_apply,one_mul]
  next => exact ha

theorem startingDatum_genuine (hb : Realizes C .M)
    (hz : Analysis.RootDensity.Valid .M C.gradingSignature.1 C.gradingSignature.2)
    (i : (orbitRanks C xs).points) :
    (startingDatum hb hz h i).action (deck C) = -1 := by
  rw [startingDatum_action,ite_eq_right (by simp)]
  rfl

theorem startingDatum_trivial (hm : b ≠ .M) (he : b = .B → C.gradingSignature.1 ≠ 0)
    (i : (orbitRanks C xs).points) (g : group C b) :
    (startingDatum hb hz h i).action g = 1 := by
  rw [startingDatum_action,ite_eq_right (fun a ↦ he a.1 a.2),SquareRoot.trivial C b hm]
  rfl

end BMSZ.Homogeneous
