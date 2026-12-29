import CombUnipotent.AC.TraceClosure

/-! # From primitive coadjoint orbits to full classical Jordan strata -/

noncomputable section
namespace BMSZ.AC.ClassicalOrbit
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  [FiniteDimensional ℂ V]


/-- Issue 205. Saturation is by the full isometry group, even for very even partitions. -/
def OrbitMatrices (Q : ClassicalSpace V) : Prop :=
  ∀ O : (data Q).Orbit, ∃ ys : DualPart, (shape Q ys).Nonempty ∧
    tracePoint Q '' shape Q ys =
      (⋃ g : Q.isometryGroup, Isometry.dual g '' O.carrier) ∧
    O.variety ⊆ tracePoint Q '' shapeClosure Q ys

theorem saturate {ys : DualPart} {S : Set (Dual ℂ (matrixLie Q))} (hne : S.Nonempty)
    (h : ∀ ξ ∈ S, matrix Q ξ ∈ shape Q ys) :
    tracePoint Q '' shape Q ys = ⋃ g : Q.isometryGroup, Isometry.dual g '' S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨ξ,hξ⟩ := hne
    rw [shape_orbit (h ξ hξ)] at hx
    obtain ⟨g,hg,rfl⟩ := hx
    let a : Q.isometryGroup := ⟨g,hg⟩
    refine Set.mem_iUnion.mpr ⟨a⁻¹,ξ,hξ,?_⟩
    exact (congrArg (Isometry.dual a⁻¹) (recover ξ).symm).trans (dual_trace _ _)
  intro ξ hξ
  obtain ⟨g,η,hη,rfl⟩ := Set.mem_iUnion.mp hξ
  exact ⟨g.val.symm.conj (matrix Q η),shape_conjugate (h η hη) (g⁻¹).prop,
    (dual_trace g _).symm.trans (congrArg (Isometry.dual g) (recover η))⟩

theorem closure_stable {ys : DualPart} (g : Q.isometryGroup) :
    Isometry.dual g '' (tracePoint Q '' shapeClosure Q ys) ⊆
      tracePoint Q '' shapeClosure Q ys := by
  let := Zariski.topology (Module.End ℂ V)
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨g.val.symm.conj x,?_,(dual_trace _ _).symm⟩
  have hc : Continuous g.val.symm.conj :=
    Zariski.continuous_linear g.val.symm.conj.toLinearMap
  have hs : shape Q ys ⊆ g.val.symm.conj ⁻¹' shapeClosure Q ys :=
    fun _ h ↦ _root_.subset_closure (shape_conjugate h (g⁻¹).prop)
  exact closure_minimal hs (isClosed_closure.preimage hc) hx

theorem orbit_matrices (Q : ClassicalSpace V) : OrbitMatrices Q := by
  intro O
  obtain ⟨ξ,hξ⟩ := O.orbit
  have hn : 0 ∈ AV.closure ((data Q).coadjoint ξ) := hξ.symm ▸ O.nil
  let ys := jordanColumns (matrix Q ξ) (finrank ℂ V)
  have hc : HasColumns (matrix Q ξ) ys := nilpotent_columns (nilpotent (Q := Q) hn)
  have h (η) (hη : η ∈ O.carrier) : matrix Q η ∈ shape Q ys := by
    rw [← hξ] at hη
    obtain ⟨g,hg⟩ := coadjoint (Q := Q) hη
    exact ⟨skew _,by rw [hg]; exact hc.conj g⟩
  exact ⟨ys,⟨_,skew _,hc⟩,saturate O.nonempty h,matrix_closure h⟩

end BMSZ.AC.ClassicalOrbit
