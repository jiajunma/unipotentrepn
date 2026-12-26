import CombUnipotent.Orbit.RealTranslate
import CombUnipotent.Orbit.ParabolicCycle
import CombUnipotent.Orbit.OpenTransport

/-! # Real induction by Definition A.1 for a given isotropic subspace -/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module LinearMap ClassicalSpace Analysis SYD

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} (hp : Isotropic C P) {s : Kind}
  {N : Module.End ℂ (middle C P)} {M : Set (Module.End ℂ (middle C P))}
  {X : Module.End ℂ (Blocks C P)} {Y : Module.End ℂ V}
  {l : ℕ} {xs : DualPart}

section
variable (hn : RealElement hp.adapted.space N) (he : N^l = 0)
  (hm : ∀ N' ∈ M, RealOrbit hp.adapted.space N N')
  (hN : N ∈ M) (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
  (hb : finrank ℂ (radical hp.adapted.space.B (ker N)) ≤ finrank ℂ P)
include hn he hm

theorem family_nilpotent (hy : Y ∈ hp.realFamily M) : RealElement C Y ∧ Y^(l+2) = 0 := by
  obtain ⟨X,rfl⟩ := hp.coordinates.conj.surjective Y
  have hf := (hp.coordinate_family
    (fun N' h ↦ (Parabolic.same_source (hm N' h) hn he).choose) X).mpr hy
  obtain ⟨hx,hx'⟩ := Parabolic.family_real hm hn he hf
  have hc := Conjugate.of_preserves (C.rebase_preserves hp.coordinates) X
  exact ⟨hc.realElement hx,hc.nilpotent hx'⟩

include hN hs hk hb

theorem family_cycle : OpenCycle C P (hp.realFamily M) (l+2)
    (inductionMap s (finrank ℂ P) (basis (hn.read l))) := by
  have hu := hp.wittData.open_cycle (hp.adapted.row hs) hn he hk hb hm hN
  have hr := hu.map (C.rebase_preserves hp.coordinates) (hp.coordinate_family
    (fun N' h ↦ (Parabolic.same_source (hm N' h) hn he).choose))
  rwa [hp.axis_eq] at hr

end

section
variable (hs : RowType C s 0) (hn : RealElement hp.adapted.space N) (he : N^l = 0)
  (hk : 0 < finrank ℂ P)
  (hb : finrank ℂ (radical hp.adapted.space.B (ker N)) ≤ finrank ℂ P)
include hn he

theorem induction_nilpotent (hy : Y ∈ hp.realInductionSet N) :
    RealElement C Y ∧ Y^(l+2) = 0 := hp.family_nilpotent hn he (fun _ h ↦ h) hy

include hs hk hb

theorem induction_cycle : OpenCycle C P (hp.realInductionSet N) (l+2)
    (inductionMap s (finrank ℂ P) (basis (hn.read l))) :=
  hp.family_cycle hn he (M := {N' | RealOrbit hp.adapted.space N N'}) (fun _ h ↦ h)
    (.refl _ _) hs hk hb

theorem translate_cycle : OpenCycle C P (hp.realTranslate N) (l+2)
    (inductionMap s (finrank ℂ P) (basis (hn.read l))) := by
  have hf : hp.realFamily {N} = hp.realTranslate N := by ext; simp [realFamily]
  rw [← hf]
  exact hp.family_cycle hn he (by rintro _ (rfl : _ = N); exact .refl _ _) (Set.mem_singleton N)
    hs hk hb

/-- The unsigned hypotheses are exactly positivity of the dimension
of E and (A.6). The open orbit and its multiplicity are geometric. -/
theorem induction_iff {u : Cycle} :
    OpenCycle C P (hp.realInductionSet N) (l+2) u ↔
    u = inductionMap s (finrank ℂ P) (basis (hn.read l)) := by
  have h := hp.induction_cycle hs hn he hk hb
  exact ⟨fun g ↦ g.unique h,fun e ↦ e.symm ▸ h⟩

theorem induced_orbit_iff {m : ℕ} (hy : RealElement C Y) (hy' : Y^m = 0) :
    OpenOrbit C Y (hp.realInductionSet N) ↔
      ∃ z ∈ choices s (finrank ℂ P) (hn.read l),
        point (term s (finrank ℂ P) (hn.read l) z) = point (hy.read m) := by
  rw [(hp.induction_cycle hs hn he hk hb).orbit_iff
    (fun _ ↦ hp.induction_nilpotent hn he) hy hy',inductionMap_basis,SYD.mem_support]

theorem induced_index (hy : Y ∈ hp.realInductionSet N) (ho : OpenOrbit C Y (hp.realInductionSet N)) :
    orbitIndex C Y P = multiplicity s (finrank ℂ P) (finrank ℂ (ker N)) := by
  obtain ⟨hr,he'⟩ := hp.induction_nilpotent hn he hy
  obtain ⟨z,hz,hp'⟩ := (hp.induced_orbit_iff hs hn he hk hb hr he').mp ho
  have hi := (hp.induction_cycle hs hn he hk hb).weight Y hr hy ho
  rw [← hp',inductionMap_basis,SYD.coefficient hz,← first_cols,(hn.read_columns he).first_eq] at hi
  exact_mod_cast hi.symm

end
end BMSZ.Orbit.Isotropic
