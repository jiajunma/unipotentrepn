import CombUnipotent.Theory.WavefrontLower

/-! # Projecting each real induced contribution to one complex shape -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

open Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} (hp : Isotropic C P)
  {N : Module.End ℂ (middle C P)} {T : Module.End ℂ V} {ys : DualPart}

/-- Projection of a real basis vector to the prescribed middle shape. -/
def restrictSource (ys : DualPart) (hN : RealElement hp.adapted.space N) :
    OrbitCycle hp.adapted.space ys :=
  if h : HasColumns N ys then Finsupp.single (RealClasses.ofMatrix hN h) 1 else 0

/-- Conditions A.1 and A.2 at the target classes of the requested shape
only. Other open orbits are allowed, as is an empty intersection. -/
structure Projected {zs : DualPart} (N : Module.End ℂ (middle C P))
    (a : OrbitCycle C zs) : Prop where
  support : ∀ z, z ∈ a.support ↔
    ∃ (T : Module.End ℂ V) (ht : RealElement C T) (hc : HasColumns T zs),
      T ∈ hp.realInductionSet N ∧ OpenOrbit C T (hp.realInductionSet N) ∧
        RealClasses.ofMatrix ht hc = z
  weight : ∀ (T : Module.End ℂ V) (ht : RealElement C T) (hc : HasColumns T zs),
    T ∈ hp.realInductionSet N → OpenOrbit C T (hp.realInductionSet N) →
      a (RealClasses.ofMatrix ht hc) = orbitIndex C T P

variable {s : Kind} {a : OrbitCycle C (induceComplex s (finrank ℂ P) ys)}
  (hN : RealElement hp.adapted.space N)
  (hb : Below N ys) (hd : finrank ℂ (middle C P) = ys.sum) (ha : Projected hp N a)

include hN hb hd ha

/-- Lower source strata have identically zero projection in the target. -/
theorem lower_zero (h : ¬ HasColumns N ys) : a = 0 := by
  ext z
  apply Finsupp.notMem_support_iff.mp
  intro hz
  obtain ⟨_,_,hc,ht,_,_⟩ := (ha.support z).mp hz
  exact h (top_requires_top hp hN hb hd ht hc)

/-- Restriction to the top shape commutes with real induction.
There is no completeness assumption on the top target stratum. -/
theorem projected_eq (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hc : second ys ≤ finrank ℂ P) :
    a = hp.orbitMap s ys (restrictSource hp ys hN) := by
  by_cases h : HasColumns N ys
  · rw [restrictSource,dite_eq_left h]
    exact (hp.geometric_cycle_iff hs hk hc hN h).mp
      ⟨fun _ hh ↦ hp.open_columns hs hk hc hN h hh,ha.support,ha.weight⟩
  rw [restrictSource,dite_eq_right h,map_zero]
  exact lower_zero hp hN hb hd ha h

end WavefrontRow
end BMSZ.Theory
