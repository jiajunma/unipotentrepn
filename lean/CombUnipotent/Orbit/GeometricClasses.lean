import CombUnipotent.Orbit.AmbientOpen
import CombUnipotent.Orbit.UniqueInduction

/-! # The geometric induction of cycles on actual real orbit classes -/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module LinearMap ClassicalSpace Analysis SYD

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} (hp : Isotropic C P) {s : Kind}
  {N : Module.End ℂ (middle C P)} {M : Set (Module.End ℂ (middle C P))}
  {X : Module.End ℂ (Blocks C P)} {Y : Module.End ℂ V}
  {l : ℕ} {xs : DualPart}

open RealClasses

/-- There are no signed diagrams or rank thresholds in the support
test. Completeness also checks that no open orbit has a different shape. -/
structure GeometricCycle (hp : Isotropic C P) (N : Module.End ℂ (middle C P))
    {ys : DualPart} (w : OrbitCycle C ys) : Prop where
  complete : ∀ Y, OpenOrbit C Y (hp.realInductionSet N) → HasColumns Y ys
  support : ∀ u, u ∈ w.support ↔ ∃ (Y : Module.End ℂ V) (hy : RealElement C Y)
    (hc : HasColumns Y ys), Y ∈ hp.realInductionSet N ∧ OpenOrbit C Y (hp.realInductionSet N) ∧
      ofMatrix hy hc = u
  weight : ∀ (Y : Module.End ℂ V) (hy : RealElement C Y) (hc : HasColumns Y ys),
    Y ∈ hp.realInductionSet N → OpenOrbit C Y (hp.realInductionSet N) →
      w (ofMatrix hy hc) = orbitIndex C Y P

theorem GeometricCycle.unique {hp : Isotropic C P} {ys : DualPart} {w u : OrbitCycle C ys}
    (h : hp.GeometricCycle N w) (g : hp.GeometricCycle N u) : w = u := by
  ext v
  by_cases hv : v ∈ w.support
  · obtain ⟨Y,hy,hc,ha,ho,rfl⟩ := (h.support v).mp hv
    exact (h.weight Y hy hc ha ho).trans (g.weight Y hy hc ha ho).symm
  · have ht := mt ((h.support v).trans (g.support v).symm).mpr hv
    rw [Finsupp.notMem_support_iff.mp hv,Finsupp.notMem_support_iff.mp ht]

section
variable (hs : RowType C s 0) (hk : 0 < finrank ℂ P) (hb : second xs ≤ finrank ℂ P)
  (hn : RealElement hp.adapted.space N) (hc : HasColumns N xs)

include hs hk hb hn hc

theorem open_columns (ho : OpenOrbit C Y (hp.realInductionSet N)) :
    HasColumns Y (induceComplex s (finrank ℂ P) xs) := by
  obtain ⟨X,rfl⟩ := hp.coordinates.conj.surjective Y
  have he := Conjugate.of_preserves (C.rebase_preserves hp.coordinates) X
  let M := {N' | RealOrbit hp.adapted.space N N'}
  have hm : ∀ N' ∈ M, RealOrbit hp.adapted.space N N' := fun _ h ↦ h
  have hM : ∀ N' ∈ M, RealElement hp.adapted.space N' :=
    fun _ h ↦ (Parabolic.same_source h hn hc.kill).choose
  have h := (he.open_iff (hp.coordinate_family hM)).mpr ho
  have hx := ((hp.wittData.family_open_iff (hp.adapted.row hs) hn hc.kill hm hc hk
    (by rwa [dim_radical_ker hn.skew hc])).mp h).2
  exact hx.conj hp.coordinates

theorem geometric_basis :
    hp.GeometricCycle N (hp.orbitMap s xs (Finsupp.single (ofMatrix hn hc) 1)) := by
  let w := hp.orbitMap s xs (Finsupp.single (ofMatrix hn hc) 1)
  have h : OpenCycle C P (hp.realInductionSet N) (xs.length+2) (encode w) := by
    rw [hp.induction_iff hs hn hc.kill hk (by rwa [dim_radical_ker hn.skew hc])]
    exact (hp.encode_map hs hk hb _).trans (by rw [encode_single])
  refine ⟨fun _ ↦ hp.open_columns hs hk hb hn hc,?_,?_⟩
  · intro u
    have hf : label u ∈ (encode w).support ↔ u ∈ w.support := by
      rw [Finsupp.mem_support_iff,encode_at,Finsupp.mem_support_iff]
    rw [← hf,h.support]
    constructor
    · rintro ⟨Y,hy,ha,he,ho,hp'⟩
      have hg := hp.open_columns hs hk hb hn hc ho
      exact ⟨Y,hy,hg,ha,ho,injective ((label_matrix _ _ he).trans hp')⟩
    · rintro ⟨Y,hy,hg,ha,ho,rfl⟩
      have he := (hp.induction_nilpotent hn hc.kill ha).2
      exact ⟨Y,hy,ha,he,ho,(label_matrix _ _ he).symm⟩
  · intro Y hy hg ha ho
    rw [← encode_at,label_matrix hy _ (hp.induction_nilpotent hn hc.kill ha).2]
    exact h.weight Y hy ha ho

theorem geometric_cycle_iff {w : OrbitCycle C (induceComplex s (finrank ℂ P) xs)} :
    hp.GeometricCycle N w ↔ w = hp.orbitMap s xs (Finsupp.single (ofMatrix hn hc) 1) := by
  have h := hp.geometric_basis hs hk hb hn hc
  exact ⟨fun g ↦ g.unique h,fun e ↦ e.symm ▸ h⟩

end
end BMSZ.Orbit.Isotropic
