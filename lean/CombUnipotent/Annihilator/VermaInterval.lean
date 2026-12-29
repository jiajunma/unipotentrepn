import CombUnipotent.Annihilator.HighestModulo
import CombUnipotent.Annihilator.VermaCentral

/-! # Highest weights detected in every strict interval of Verma submodules -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

variable (ν : B.Weight)

theorem central_on_verma (z : Subalgebra.center ℂ D.U) (x : R.verma ν) :
    z.val • x = R.canonical.χ ν z • x := by
  have ht := (R.scalar_iff ν _ _).mp (R.canonical.on_verma ν z)
  obtain ⟨a,rfl⟩ := R.presented_cyclic ν x
  change (R.presented ν).d z.val ((R.presented ν).d a (R.vector ν)) =
    R.canonical.χ ν z • ((R.presented ν).d a (R.vector ν))
  rw [← mul_apply_eq_comp,← map_mul,← Subalgebra.mem_center_iff.mp z.prop,
    map_mul,mul_apply_eq_comp,ht,map_smul]

theorem central_mod_verma (U : Submodule D.U (R.verma ν))
    (μ : B.Weight) (x : R.verma ν) (hne : x ∉ U)
    (hr : R.relations μ ≤ PBW.relations (differentiated D.U (R.verma ν ⧸ U)) (U.mkQ x)) :
    R.canonical.χ ν = R.canonical.χ μ := by
  have hv : U.mkQ x ≠ 0 := fun e ↦ hne ((Submodule.Quotient.mk_eq_zero U).mp e)
  apply AlgHom.ext
  intro z
  apply smul_left_injective ℂ hv
  let M := differentiated D.U (R.verma ν ⧸ U)
  have he : M.d (z.val - algebraMap ℂ D.U (R.canonical.χ μ z)) (U.mkQ x) = 0 :=
    hr (R.canonical.on_verma μ z)
  rw [map_sub,AlgHom.commutes] at he
  change z.val • U.mkQ x - R.canonical.χ μ z • U.mkQ x = 0 at he
  rw [sub_eq_zero] at he
  rw [← U.mkQ.map_smul,R.central_on_verma,LinearMap.map_smul_of_tower] at he
  exact he

theorem interval_weight (ho : CentreOrbits R) {U V : Submodule D.U (R.verma ν)} (h : U < V) :
    ∃ (w : R.weyl) (v : R.verma ν), v ∈ V ∧ v ∉ U ∧
      v ∈ B.spaceAt (R.presented ν) (w.val ν - R.rho) := by
  obtain ⟨μ,x,hx,hn,hr⟩ := R.highest_interval (R.presented_belongs ν).2 h
  obtain ⟨w,rfl⟩ := (ho R.canonical ν μ).mp (R.central_mod_verma ν U μ x hn hr)
  obtain ⟨e,he⟩ := R.of_words (R.presented_kernel ν).ge
    (R.verma_pbw ν _ _ (R.presented_kernel ν) (R.presented_cyclic ν))
  obtain ⟨p,hp,hm⟩ := he.project (w.val ν - R.rho) x
  refine ⟨w,p • x,V.smul_mem p hx,?_,hm⟩
  intro hpx
  apply hn
  have ha : p • U.mkQ x = U.mkQ x :=
    hp (differentiated D.U (R.verma ν ⧸ U)) _ (R.highest_weight hr)
  exact (Submodule.Quotient.mk_eq_zero U).mp (show U.mkQ x = 0 by
    rw [← ha,← map_smul]
    exact (Submodule.Quotient.mk_eq_zero U).mpr hpx)

end Flag.Roots
end BMSZ.Counting.Continuation.AV
