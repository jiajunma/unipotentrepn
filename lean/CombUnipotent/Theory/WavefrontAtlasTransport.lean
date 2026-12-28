import CombUnipotent.Theory.WavefrontPatchOrbit

/-! # Transport of the tangent space by arbitrary real isometries -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (k : C.realGroup) (X : Module.End ℂ V)

def adMatrix : Chart V ≃L[ℝ] Chart V :=
  ((chart.symm.trans (k.val.conj.trans chart)).restrictScalars ℝ).toContinuousLinearEquiv

theorem adMatrix_real (a : realLie C) : adMatrix k a.val ∈ realLie C :=
  (groupConj_preserves k a.val).realElement a.prop

theorem adMatrix_phase (x y : Chart V) :
    pairing (adMatrix k x) (adMatrix k y) = pairing x y := by
  refine (pairing_invariant k.val (chart.symm x) (chart.symm y)).trans ?_
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem adMatrix_diagonal :
    adMatrix k (chart X) = chart (k.val.conj X) := by
  change chart (k.val.conj (chart.symm (chart X))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem adMatrix_tangent (a : Chart V) :
    adMatrix k (orbitDifferential X a) =
      orbitDifferential (k.val.conj X) (adMatrix k a) := by
  obtain ⟨A,rfl⟩ := chart.surjective a
  rw [orbitDifferential_eval,adMatrix_diagonal,adMatrix_diagonal,orbitDifferential_eval,
    map_sub]
  have he (A B : Module.End ℂ V) :
      k.val.conj (A * B) = k.val.conj A * k.val.conj B := k.val.conj_comp B A
  rw [he,he]

def adVector : orbitTangent C X →ₗ[ℝ] orbitTangent C (k.val.conj X) :=
  ((adMatrix k).toLinearEquiv.toLinearMap.comp (orbitTangent C X).subtype).codRestrict _
    fun v ↦ by
      obtain ⟨a,ha,e⟩ := v.prop
      refine ⟨_,adMatrix_real k ⟨a,ha⟩,?_⟩
      change orbitDifferential _ (adMatrix k a) = adMatrix k v.val
      rw [← adMatrix_tangent,e]

theorem adVector_val (v : orbitTangent C X) :
    (adVector k X v).val = adMatrix k v.val := rfl

def adTransport : orbitTangent C X ≃ₗ[ℝ] orbitTangent C (k.val.conj X) :=
  LinearEquiv.ofBijective (adVector k X) (by
    refine ⟨fun _ _ he ↦ Subtype.ext ((adMatrix k).injective (congrArg Subtype.val he)),?_⟩
    intro v
    obtain ⟨a,rfl⟩ := orbitVector_onto C (k.val.conj X) v
    let x := adMatrix k⁻¹ a.val
    have hx : x ∈ realLie C := adMatrix_real k⁻¹ a
    have he : adMatrix k x = a.val := by
      change groupConj k (groupConj k⁻¹ a.val) = _
      rw [← groupConj_mul,mul_inv_cancel,groupConj_one]
    refine ⟨orbitVector C X ⟨x,hx⟩,Subtype.ext ?_⟩
    exact (adMatrix_tangent k X x).trans (congrArg (orbitDifferential _) he))

theorem adTransport_val (v : orbitTangent C X) :
    (adTransport k X v).val = adMatrix k v.val := rfl

theorem kirillov_ad (u v : orbitTangent C X) :
    kirillov C (k.val.conj X) (adTransport k X u) (adTransport k X v) =
      kirillov C X u v := by
  obtain ⟨a,rfl⟩ := orbitVector_onto C X u
  rw [kirillov_apply _ _ (show orbitDifferential _ (adMatrix k a.val) =
    (adTransport k X (orbitVector C X a)).val from (adMatrix_tangent k X a.val).symm),
    kirillov_vector,adTransport_val]
  exact adMatrix_phase k _ _

end BMSZ.Theory.WavefrontRow.Incidence.Germs
