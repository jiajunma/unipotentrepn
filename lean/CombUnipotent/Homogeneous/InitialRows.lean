import CombUnipotent.Homogeneous.InitialReading

/-! # The small signed diagrams and their row signs -/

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

def initialRows (b : Analysis.Kind) (z : Signs) : SYD := if b = .B then [z] else []

def initialShape (b : Analysis.Kind) : DualPart := if b = .B then [1] else []

theorem initialRows_spec {z : Signs} (hv : Analysis.RootDensity.Valid b z.1 z.2)
    (hn : z.1 + z.2 ≤ 1) :
    SYD.Typed b (initialRows b z) ∧ SYD.HasShape (initialRows b z) (initialShape b) ∧
    SYD.sig (initialRows b z) = z := by
  obtain ⟨p,q⟩ := z
  obtain ⟨hr,he⟩ := (Analysis.SectionTen.valid_iff.mp hv)
  have hp : p + q = if b = .B then 1 else 0 :=
    (Nat.mod_eq_of_lt (show p + q < 2 by omega)).symm.trans he
  by_cases hk : b = .B
  · subst b
    rw [ite_eq_left rfl] at hp
    refine ⟨⟨hr,trivial⟩,?_,?_⟩
    · suffices SYD.cols [(p,q)] = [1] by
        intro i
        exact congrArg (fun xs : DualPart ↦ xs.getD i 0) this
      simpa [SYD.cols,SYD.rows] using hp
    simp [initialRows,SYD.sig,SYD.fc]
  rw [ite_eq_right hk] at hp
  rw [initialRows,ite_eq_right hk,initialShape,ite_eq_right hk]
  exact ⟨trivial,fun _ ↦ rfl,Prod.ext (show 0 = p by omega) (show 0 = q by omega)⟩

theorem initialRows_mark {z : Signs} (hv : Analysis.RootDensity.Valid b z.1 z.2)
    (hn : z.1 + z.2 ≤ 1) :
    (if b = .B ∧ z.1 = 0 then
        linearTwist (-1) (-1) (generator (positive (initialRows b z)))
      else generator (positive (initialRows b z))) = originCycle b z := by
  by_cases hk : b = .B
  · subst b
    obtain ⟨p,q⟩ := z
    change (p+q)%2 = 1 at hv
    change p+q ≤ 1 at hn
    rcases (show (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [ite_eq_left ⟨rfl,rfl⟩,twist_generator]
      rfl
    rfl
  simp [hk,originCycle,initialRows,positive]

end BMSZ.Homogeneous
