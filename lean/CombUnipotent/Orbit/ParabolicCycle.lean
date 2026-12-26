import CombUnipotent.Orbit.ParabolicGeometry
import CombUnipotent.Orbit.OpenCycle

/-! # The cycle of Definition A.2 on the full parabolic family -/

noncomputable section

namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A : V →ₗ[ℂ] U}
  {T : W →ₗ[ℂ] U} {s : Kind} {L : Submodule ℂ V}
  {X Y R : Module.End ℂ (U × V × W)} {M : Set (Module.End ℂ V)}
  {N' : Module.End ℂ V} {l : ℕ} {xs : DualPart}
open SYD

namespace WittData
variable (Z : WittData C D H)
variable (hs : RowType C s 0) (hn : RealElement C N) (he : N^l = 0)
  (hk : 0 < finrank ℂ U) (hb : finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U)
  (hm : ∀ N' ∈ M, RealOrbit C N N') (hN : N ∈ M)

include Z hs hn he hk hb hm

theorem family_index (hx : RealElement H X) (ha : X ∈ family C D H M)
    (ho : OpenOrbit H X (family C D H M)) :
    point (hx.read (l+2)) ∈ (inductionMap s (finrank ℂ U) (basis (hn.read l))).support ∧
    inductionMap s (finrank ℂ U) (basis (hn.read l)) (point (hx.read (l+2))) =
      orbitIndex H X (axis U V W) := by
  have hc := hn.read_columns he
  have hr := ((Z.family_open_iff hs hn he hm hc hk hb).mp ho).2
  obtain ⟨N',hN',_,A,T,rfl⟩ := ha
  obtain ⟨hn',he',hp⟩ := same_source (hm _ hN') hn he
  have hc' : HasColumns N' (cols (hn.read l)) :=
    fun i ↦ ((hm _ hN').ranks i).symm.trans (hc i)
  have hf := Z.sharp_index hs hn' he' hk hx (Sharp.of_columns hc' hr)
  simpa only [basis,hp] using hf

include hN

/-- This includes both the complete Levi orbit and an arbitrary
single translate. The cycle is defined without a slice or a rank test. -/
theorem open_cycle :
    OpenCycle H (axis U V W) (family C D H M) (l+2)
      (inductionMap s (finrank ℂ U) (basis (hn.read l))) := by
  refine ⟨fun p ↦ ⟨?_,?_⟩,fun X hx ha ho ↦ (Z.family_index hs hn he hk hb hm hx ha ho).2⟩
  · intro hv
    obtain ⟨L,hL⟩ := hn.slice hs
    obtain ⟨A,T,hw,_,rfl⟩ := (Z.support_iff hs hn he hk hb hL).mp hv
    have ha : (assemble C D N A T).block ∈ family C D H M := ⟨N,hN,hw.target,A,T,rfl⟩
    refine ⟨_,hw.target,ha,WittBlock.nilpotence_bound he,?_,rfl⟩
    rw [Z.family_open_iff hs hn he hm (hn.read_columns he) hk hb]
    exact ⟨⟨_,ha,.refl _ _⟩,hw.columns (hn.read_columns he)⟩
  · rintro ⟨X,hx,ha,_,ho,rfl⟩
    exact (Z.family_index hs hn he hk hb hm hx ha ho).1

theorem open_cycle_iff {u : Cycle} :
    OpenCycle H (axis U V W) (family C D H M) (l+2) u ↔
      u = inductionMap s (finrank ℂ U) (basis (hn.read l)) := by
  have hu := Z.open_cycle hs hn he hk hb hm hN
  exact ⟨fun h ↦ h.unique hu,fun he ↦ he.symm ▸ hu⟩

theorem prop_A_6_7 {m : ℕ} (hx : RealElement H X) (hx' : X^m = 0) :
    OpenOrbit H X (family C D H M) ↔
    ∃ z ∈ choices s (finrank ℂ U) (hn.read l),
      point (term s (finrank ℂ U) (hn.read l) z) = point (hx.read m) := by
  rw [(Z.open_cycle hs hn he hk hb hm hN).orbit_iff (fun _ ↦ family_real hm hn he) hx hx',
    inductionMap_basis,SYD.mem_support]

end WittData
end BMSZ.Orbit.Parabolic
