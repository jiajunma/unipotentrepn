import CombUnipotent.Theory.WavefrontProjection

/-! # The projected statement of Appendix A.3 with all source terms -/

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
variable {s : Kind} (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
  (hd : finrank ℂ (middle C P) = ys.sum) (hc : second ys ≤ finrank ℂ P)

include hs hk hd hc in
theorem projected_unique (hN : RealElement hp.adapted.space N) (hb : Below N ys) :
    ∃! a : OrbitCycle C (induceComplex s (finrank ℂ P) ys), Projected hp N a := by
  refine ⟨hp.orbitMap s ys (restrictSource hp ys hN),?_,
    fun _ ha ↦ projected_eq hp hN hb hd ha hs hk hc⟩
  by_cases h : HasColumns N ys
  · rw [restrictSource,dite_eq_left h]
    have hg := hp.geometric_basis hs hk hc hN h
    exact ⟨hg.support,hg.weight⟩
  rw [restrictSource,dite_eq_right h,map_zero]
  constructor
  · intro z
    refine ⟨fun hz ↦ False.elim (by simp at hz),?_⟩
    rintro ⟨_,_,hx,ht,_,_⟩
    exact False.elim (h (top_requires_top hp hN hb hd ht hx))
  · intro _ _ hx ht _
    exact False.elim (h (top_requires_top hp hN hb hd ht hx))

/-- A finite wavefront expansion supported in the source orbit closure.
Terms on smaller orbits and arbitrary integer coefficients are allowed. -/
structure Expansion (ys : DualPart) where
  ι : Type
  [finite : Fintype ι]
  N : ι → Module.End ℂ (middle C P)
  coeff : ι → ℤ
  real : ∀ j, RealElement hp.adapted.space (N j)
  below : ∀ j, Below (N j) ys

attribute [instance] Expansion.finite

variable (w : Expansion hp ys)

def top : OrbitCycle hp.adapted.space ys :=
  ∑ j, w.coeff j • restrictSource hp ys (w.real j)

/-- The coefficient statement of Theorem A.3 after projecting its output
to the prescribed complex shape. No support bound for the induced module
is included here. The contributions use only Definitions A.1 and A.2. -/
def Appendix (n : OrbitCycle C (induceComplex s (finrank ℂ P) ys)) : Prop :=
  ∀ a : w.ι → OrbitCycle C (induceComplex s (finrank ℂ P) ys),
    (∀ j, Projected hp (w.N j) (a j)) → n = ∑ j, w.coeff j • a j

include hs hk hd hc in
theorem top_formula {n : OrbitCycle C (induceComplex s (finrank ℂ P) ys)}
    (hw : Appendix hp w n) :
    n = hp.orbitMap s ys (top hp w) := by
  choose a ha using fun j ↦ (projected_unique hp hs hk hd hc (w.real j) (w.below j)).exists
  rw [hw a ha,top,map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul,projected_eq hp (w.real j) (w.below j) hd (ha j) hs hk hc]

end WavefrontRow
end BMSZ.Theory
