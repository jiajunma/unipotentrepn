import CombUnipotent.Orbit.ParabolicQuotient

/-! # Every induced orbit meets the sharp locus over the given middle element -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
variable {X : Module.End ℂ (U × V × W)} {l : ℕ}

namespace WittData
variable (Z : WittData C D H) (hs : RowType C s 0) (hn : RealElement C N)
  (he : N^l = 0) (hk : 0 < finrank ℂ U)
  (hb : finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U)
include Z hs hn he hk hb


theorem induced_iff_sharp (hx : X ∈ fibre C D H N) :
    X ∈ Induced C D H N ↔ Sharp (orthogonal s) (finrank ℂ U) N X := by
  have hc := hn.read_columns he
  unfold Induced
  rw [Set.mem_ofPred_eq,Z.family_open_iff hs hn he (fun _ h ↦ h) hc hk hb,
    Z.fibre_shape hs hn hc hx]
  exact and_iff_right ⟨_,⟨N,.refl _ _,hx⟩,.refl _ _⟩

theorem induced_meets (hx : X ∈ Induced C D H N) :
    ∃ A T, RealElement H (assemble C D N A T).block ∧
      Sharp (orthogonal s) (finrank ℂ U) N (assemble C D N A T).block ∧
      RealOrbit H (assemble C D N A T).block X := by
  obtain ⟨hr,ht⟩ := induced_real hn he hx
  have hf : ∀ Y ∈ family C D H {N' | RealOrbit C N N'}, RealElement H Y ∧ Y^(l+2) = 0 :=
    fun _ ↦ family_real (fun _ h ↦ h) hn he
  have hp := ((Z.open_cycle (M := {N' | RealOrbit C N N'}) hs hn he hk hb
    (fun _ h ↦ h) (RealOrbit.refl _ _)).orbit_iff hf hr ht).mp hx
  obtain ⟨L,hL⟩ := hn.slice hs
  obtain ⟨A,T,hw,_,hh⟩ := (Z.support_iff hs hn he hk hb hL).mp hp
  exact ⟨A,T,hw.target,hw.sharp,
    (RealOrbit.iff_point hw.target hr (WittBlock.nilpotence_bound he) ht).mpr hh⟩

theorem induced_at_fixed (hu : finrank ℂ (ker N) ≤ finrank ℂ U)
    (ha : Intertwines C.J Z.left A) (hm : MaxLeading (orthogonal s) C N A)
    (hx : X ∈ Induced C D H N) :
    ∃ T, RealElement H (assemble C D N A T).block ∧
      Sharp (orthogonal s) (finrank ℂ U) N (assemble C D N A T).block ∧
      RealOrbit H (assemble C D N A T).block X := by
  obtain ⟨B,R,hy,hr,h⟩ := Z.induced_meets hs hn he hk hb hx
  have hB := (Z.raw hy).1
  have hl := Z.transitive hs hn hu hB (Z.sharp_leading hs hn hy hr) ha hm
  obtain ⟨g,hg,hk'⟩ := (Z.leading_iff hs hn hB ha).mp hl
  obtain ⟨T,ht⟩ := Z.move_leading hs hn hB ha hg hk' R
  refine ⟨T,ht.real hy,hr.mono (fun i ↦ (ht.ranks i).le),?_⟩
  obtain ⟨e,he',_⟩ := ht
  exact RealOrbit.trans ⟨e.symm,he'.symm⟩ h

end WittData
end BMSZ.Orbit.Parabolic
