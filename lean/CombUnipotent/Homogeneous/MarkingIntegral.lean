import CombUnipotent.Homogeneous.MarkingSpan

/-! # Virtual sums of admissible lines over the integers -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}
  {b : Analysis.Kind}

variable [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) (hb : Realizes C b)

open BMSZ.Orbit.MYD _root_.ILS
open scoped TensorProduct

variable {η : G →* ℂ} (J : Indexed s O) (hc : Correction s η)

def integralLine (z : admissiblePoints s O) : (familyBundles s O).K :=
  (familyBundles s O).bundle (orbitLine hs ((datumEquiv hs J.slice hb).symm z).2)

theorem integralLine_complex (z : admissiblePoints s O) :
    (1 : ℂ) ⊗ₜ[ℤ] integralLine hs hb J z = z.val := by
  obtain ⟨⟨i,e⟩,rfl⟩ := (datumEquiv hs J.slice hb).surjective z
  rw [integralLine,Equiv.symm_apply_apply]
  rfl

def assembleInt : (admissiblePoints s O →₀ ℤ) →ₗ[ℤ] (familyBundles s O).K :=
  Finsupp.linearCombination ℤ (integralLine hs hb J)

def integralLabels : (admissiblePoints s O →₀ ℤ) →ₗ[ℤ] MarkedCycle :=
  Finsupp.lmapDomain ℤ ℤ (label hs hb J hc)

theorem assembleInt_complex (u : admissiblePoints s O →₀ ℤ) :
    (1 : ℂ) ⊗ₜ[ℤ] assembleInt hs hb J u =
      assemble s O (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℂ) u) := by
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero,TensorProduct.tmul_zero,map_zero,map_zero]
  | add _ _ hx hy => rw [map_add,TensorProduct.tmul_add,hx,hy,map_add,map_add]
  | single z a =>
    rw [assembleInt,Finsupp.linearCombination_single,TensorProduct.tmul_smul,
      integralLine_complex,Finsupp.mapRange.addMonoidHom_apply,Finsupp.mapRange_single,assemble_single]
    exact (Int.cast_smul_eq_zsmul ℂ a z.val).symm

theorem assembleInt_injective : Function.Injective (assembleInt hs hb J) := by
  intro u v h
  have he := congrArg (fun a ↦ (1 : ℂ) ⊗ₜ[ℤ] a) h
  rw [assembleInt_complex,assembleInt_complex] at he
  exact Finsupp.mapRange_injective (fun a : ℤ ↦ (a : ℂ)) (Int.cast_zero)
    Int.cast_injective (assemble_injective hs hb J he)

theorem assembleInt_eq_iff (u v : admissiblePoints s O →₀ ℤ) :
    assembleInt hs hb J u = assembleInt hs hb J v ↔
      integralLabels hs hb J hc u = integralLabels hs hb J hc v := by
  rw [(assembleInt_injective hs hb J).eq_iff,integralLabels,Finsupp.lmapDomain_apply,
    Finsupp.lmapDomain_apply,(Finsupp.mapDomain_injective (label_injective hs hb J hc)).eq_iff]

theorem integral_stabilizer_eq_iff (u v : admissiblePoints s O →₀ ℤ) :
    fibreOrder (classical_family O hs) (assembleInt hs hb J u) =
      fibreOrder (classical_family O hs) (assembleInt hs hb J v) ↔
        integralLabels hs hb J hc u = integralLabels hs hb J hc v :=
  (fibreOrder (classical_family O hs)).injective.eq_iff.trans
    (assembleInt_eq_iff hs hb J hc u v)

end BMSZ.Homogeneous
