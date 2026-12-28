import CombUnipotent.Theory.WavefrontLiouvilleNormalization
import CombUnipotent.Theory.WavefrontFourierCovariance

/-! # Compact transport of the Kirillov tangent space -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (k : C.compactGroup) (X : Module.End ℂ V)

theorem compactConj_diagonal :
    compactConj k (chart X) = chart (k.val.conj X) := by
  change chart (k.val.conj (chart.symm (chart X))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem compactConj_tangent (a : Chart V) :
    compactConj k (orbitDifferential X a) =
      orbitDifferential (k.val.conj X) (compactConj k a) := by
  obtain ⟨A,rfl⟩ := chart.surjective a
  rw [orbitDifferential_eval,compactConj_diagonal,compactConj_diagonal,orbitDifferential_eval,
    map_sub]
  have he (A B : Module.End ℂ V) :
      k.val.conj (A * B) = k.val.conj A * k.val.conj B := k.val.conj_comp B A
  rw [he,he]

def transportVector : orbitTangent C X →ₗ[ℝ] orbitTangent C (k.val.conj X) :=
  ((compactConj k).toLinearEquiv.toLinearMap.comp (orbitTangent C X).subtype).codRestrict _
    fun v ↦ by
      obtain ⟨a,ha,e⟩ := v.prop
      refine ⟨_,compactConj_real k ⟨a,ha⟩,?_⟩
      change orbitDifferential _ (compactConj k a) = compactConj k v.val
      rw [← compactConj_tangent,e]

theorem transportVector_val (v : orbitTangent C X) :
    (transportVector k X v).val = compactConj k v.val := rfl

def orbitTransport : orbitTangent C X ≃ₗ[ℝ] orbitTangent C (k.val.conj X) :=
  LinearEquiv.ofBijective (transportVector k X) (by
    refine ⟨fun _ _ he ↦ Subtype.ext ((compactConj k).injective (congrArg Subtype.val he)),?_⟩
    intro v
    obtain ⟨a,rfl⟩ := orbitVector_onto C (k.val.conj X) v
    obtain ⟨x,rfl⟩ := (realConj k).surjective a
    exact ⟨orbitVector C X x,Subtype.ext (compactConj_tangent k X x.val)⟩)

theorem orbitTransport_val (v : orbitTangent C X) :
    (orbitTransport k X v).val = compactConj k v.val := rfl

theorem kirillov_transport (u v : orbitTangent C X) :
    kirillov C (k.val.conj X) (orbitTransport k X u) (orbitTransport k X v) =
      kirillov C X u v := by
  obtain ⟨a,rfl⟩ := orbitVector_onto C X u
  rw [kirillov_apply _ _ (show orbitDifferential _ (compactConj k a.val) =
    (orbitTransport k X (orbitVector C X a)).val from (compactConj_tangent k X a.val).symm),
    kirillov_vector,orbitTransport_val]
  exact compactConj_phase k _ _

end BMSZ.Theory.WavefrontRow.Incidence.Germs
