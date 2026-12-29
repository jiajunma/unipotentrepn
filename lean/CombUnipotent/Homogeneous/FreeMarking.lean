import CombUnipotent.Homogeneous.MarkingIntegral

/-! # Integral preimages of paired effective classes -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
  {O : OrbitRanks V xs} {b : Analysis.Kind} {η : G →* ℂ}
  [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) (hb : Realizes C b)
  (J : Indexed s O) (hc : Correction s η)

open Stabilizer Orbit.MYD _root_.ILS

theorem integralLabels_single (z : admissiblePoints s O) (n : ℤ) :
    integralLabels hs hb J hc (Finsupp.single z n) = Finsupp.single (label hs hb J hc z) n :=
  Finsupp.mapDomain_single

theorem integralLine_datum (e : Stabilizer.Data s O) :
    fibreOrder (classical_family O hs)
      (integralLine hs hb J (datumEquiv hs J.slice hb e)) = atom e.2 := by
  rw [integralLine,Equiv.symm_apply_apply]
  exact orbitLine_class hs e.2

theorem paired_decompose (p : (full s O).K × MarkedCycle) (hm : p ∈ paired s O b η) :
    ∃ u : admissiblePoints s O →₀ ℤ, (∀ z, 0 ≤ u z) ∧
      fibreOrder (classical_family O hs) (assembleInt hs hb J u) = p.1 ∧
      integralLabels hs hb J hc u = p.2 := by
  induction hm using AddSubmonoid.closure_induction with
  | mem p h =>
    obtain ⟨i,e,E,hF,hT,⟨r⟩,rfl⟩ := h
    refine ⟨Finsupp.single (datumEquiv hs J.slice hb ⟨i,e⟩) 1,?_,?_,?_⟩
    · intro z
      rw [Finsupp.single_apply]
      split <;> simp
    · rw [assembleInt,Finsupp.linearCombination_single,one_smul,integralLine_datum]
    · rw [integralLabels_single,label_read hs hb J hc e r hF hT]
      rfl
  | zero =>
    refine ⟨0,fun _ ↦ le_rfl,?_,?_⟩
    · rw [map_zero,map_zero]; rfl
    · rw [map_zero]; rfl
  | add p q _ _ hp hq =>
    obtain ⟨u,hu,he,hl⟩ := hp
    obtain ⟨v,hv,he',hl'⟩ := hq
    exact ⟨u+v,fun z ↦ add_nonneg (hu z) (hv z),
      by rw [map_add,map_add,he,he']; rfl, by rw [map_add,hl,hl']; rfl⟩

end BMSZ.Homogeneous
