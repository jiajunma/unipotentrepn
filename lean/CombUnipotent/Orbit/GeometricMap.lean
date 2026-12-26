import CombUnipotent.Orbit.GeometricClasses

/-! # Construction (9.38) with induction defined by open intersections -/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module LinearMap ClassicalSpace Analysis SYD

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} (hp : Isotropic C P) {s : Kind}
  {N : Module.End ℂ (middle C P)} {M : Set (Module.End ℂ (middle C P))}
  {X : Module.End ℂ (Blocks C P)} {Y : Module.End ℂ V}
  {l : ℕ} {xs : DualPart}

open RealClasses

/-- Conditions A.1 and A.2 on basis vectors of a linear induction map. -/
def GeometricRule (s : Kind) (xs : DualPart) (F : OrbitCycle hp.adapted.space xs →ₗ[ℤ]
    OrbitCycle C (induceComplex s (finrank ℂ P) xs)) : Prop :=
  ∀ (N : Module.End ℂ (middle C P)) (hn : RealElement hp.adapted.space N) (hc : HasColumns N xs),
    hp.GeometricCycle N (F (Finsupp.single (ofMatrix hn hc) 1))

variable {F : OrbitCycle hp.adapted.space xs →ₗ[ℤ] OrbitCycle C (induceComplex s (finrank ℂ P) xs)}
  (hs : RowType C s 0) (hk : 0 < finrank ℂ P) (hb : second xs ≤ finrank ℂ P)
include hs hk hb

theorem geometric_iff_matrix : hp.GeometricRule s xs F ↔ hp.MatrixRule s xs F := by
  constructor
  · intro h N hn hc L hL
    exact (hp.induced_iff hs hk hb hn hc hL).mpr
      ((hp.geometric_cycle_iff hs hk hb hn hc).mp (h N hn hc))
  · intro h N hn hc
    obtain ⟨L,hL⟩ := hn.slice (hp.adapted.row hs)
    exact (hp.geometric_cycle_iff hs hk hb hn hc).mpr
      ((hp.induced_iff hs hk hb hn hc hL).mp (h N hn hc L hL))

theorem geometric_rule_iff : hp.GeometricRule s xs F ↔ F = hp.orbitMap s xs :=
  (hp.geometric_iff_matrix hs hk hb).trans (hp.matrixRule_iff hs hk hb)

theorem geometric_unique : ∃! F, hp.GeometricRule s xs F :=
  ⟨_,(hp.geometric_rule_iff hs hk hb).mpr rfl,fun _ h ↦ (hp.geometric_rule_iff hs hk hb).mp h⟩

theorem geometric_formula (hf : hp.GeometricRule s xs F) :
    Function.Injective F ∧ ∀ m, encode (F m) = inductionMap s (finrank ℂ P) (encode m) :=
  hp.induction_formula hs hk hb ((hp.geometric_iff_matrix hs hk hb).mp hf)

/-- The sum over actual geometric induced sets, for arbitrary integral
coefficients. The representation-theoretic content of Theorem A.3
concerns the identification of the left hand side with a wavefront cycle. -/
theorem geometric_eq_938 (m : OrbitCycle hp.adapted.space xs)
    (a : RealClasses hp.adapted.space xs → OrbitCycle C (induceComplex s (finrank ℂ P) xs))
    (ha : ∀ v ∈ m.support, ∃ (N : Module.End ℂ (middle C P)) (hn : RealElement hp.adapted.space N)
      (hc : HasColumns N xs), ofMatrix hn hc = v ∧ hp.GeometricCycle N (a v)) :
    (∑ v ∈ m.support, m v • a v) = hp.orbitMap s xs m := by
  apply hp.orbit_eq_938 hs hk hb
  intro v hv
  obtain ⟨N,hn,hc,rfl,h⟩ := ha v hv
  obtain ⟨L,hL⟩ := hn.slice (hp.adapted.row hs)
  exact ⟨N,hn,hc,L,rfl,hL,(hp.induced_iff hs hk hb hn hc hL).mpr
    ((hp.geometric_cycle_iff hs hk hb hn hc).mp h)⟩

end BMSZ.Orbit.Isotropic
