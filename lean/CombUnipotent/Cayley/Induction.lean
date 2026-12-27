import CombUnipotent.Cayley.Cycles
import CombUnipotent.Orbit.GeometricMap

/-! # Induction of integral cycles on the graded orbits in (9.38) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

open Analysis SYD Moment Moment.Signed

variable {C : ClassicalSpace V} {s : Kind} {xs : DualPart} [FiniteDimensional ℂ V]

namespace KS

variable {P : Submodule ℂ V} (hp : Isotropic C P) (hs : RowType C s 0)

/-- Induction defined on graded orbits through open real orbits in a parabolic
induction set. The two changes of basis are given by compatible triples. -/
def induce (xs : DualPart) :
    GradedCycle hp.adapted.space xs →ₗ[ℤ] GradedCycle C (induceComplex s (finrank ℂ P) xs) :=
  (cycles hs _).toLinearMap.comp ((hp.orbitMap s xs).comp
    (cycles (hp.adapted.row hs) xs).symm.toLinearMap)

theorem induce_cycles (m : OrbitCycle hp.adapted.space xs) :
    induce hp hs xs (cycles (hp.adapted.row hs) xs m) = cycles hs _ (hp.orbitMap s xs m) := by
  simp only [induce,comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]

variable (hk : 0 < finrank ℂ P) (hb : second xs ≤ finrank ℂ P)
include hk hb

theorem induce_injective : Function.Injective (induce hp hs xs) :=
  (cycles hs _).injective.comp ((hp.orbitMap_injective hs hk hb).comp
    (cycles (hp.adapted.row hs) xs).symm.injective)

/-- On signed diagrams this is exactly (9.36)–(9.37), including the
index-two coefficient and allowing cancellation in the source. -/
theorem diagrams_induce (b : GradedCycle hp.adapted.space xs) :
    diagrams hs (induce hp hs xs b) =
      inductionMap s (finrank ℂ P) (diagrams (hp.adapted.row hs) b) := by
  obtain ⟨m,rfl⟩ := (cycles (hp.adapted.row hs) xs).surjective b
  rw [induce_cycles,diagrams_cycles,diagrams_cycles,hp.encode_map hs hk hb]

theorem geometric_induce (F : OrbitCycle hp.adapted.space xs →ₗ[ℤ]
    OrbitCycle C (induceComplex s (finrank ℂ P) xs)) (hf : hp.GeometricRule s xs F)
    (m : OrbitCycle hp.adapted.space xs) :
    cycles hs _ (F m) = induce hp hs xs (cycles (hp.adapted.row hs) xs m) := by
  rw [(hp.geometric_rule_iff hs hk hb).mp hf,induce_cycles]

/-- Comparison with the sum in Theorem A.3 for the actual open orbit sets.
Only summands of nonzero coefficient need to be supplied. -/
theorem sum_938 (m : OrbitCycle hp.adapted.space xs)
    (a : RealClasses hp.adapted.space xs → OrbitCycle C (induceComplex s (finrank ℂ P) xs))
    (ha : ∀ (v : RealClasses hp.adapted.space xs), v ∈ m.support →
      ∃ (N : Module.End ℂ (Isotropic.middle C P)) (hn : RealElement hp.adapted.space N)
      (hc : HasColumns N xs), RealClasses.ofMatrix (C := hp.adapted.space) (xs := xs) hn hc = v ∧
        hp.GeometricCycle N (a v)) :
    (∑ v ∈ m.support, m v • cycles hs (induceComplex s (finrank ℂ P) xs) (a v)) =
      induce hp hs xs (cycles (hp.adapted.row hs) xs m) := by
  rw [induce_cycles,← hp.geometric_eq_938 hs hk hb m a ha,map_sum]
  simp only [map_smul]

end KS

end BMSZ.Cayley
