import CombUnipotent.Annihilator.BorelCharacter
import CombUnipotent.Annihilator.CyclicEquivalence
import CombUnipotent.Annihilator.ChamberDirection
import CombUnipotent.Annihilator.HighestLine

/-! # Existence and uniqueness of the simple highest weight quotient -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


variable {M N : Fibre D.U} {v : M.V} {w : N.V} {ν : B.Weight}

theorem highest_quotient (h : B.LocallyFinite M) (hs : M.Simple) :
    ∃ μ : B.Weight, R.IsSimpleQuotient μ M := by
  obtain ⟨χ,v,hv,hχ⟩ := B.borel_eigen h hs.1
  have hc := B.character χ (B.eigen_character hv hχ)
  refine ⟨χ.comp B.intoBorel + R.rho,hs,v,hv,?_,PBW.generates hs hv⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨X,rfl⟩
  change M.d (D.gen X.val - algebraMap ℂ D.U
    ((χ.comp B.intoBorel + R.rho - R.rho) (B.pr X))) v = 0
  rw [add_sub_cancel_right,map_sub,LinearMap.sub_apply,AlgHom.commutes,sub_eq_zero,hχ X,
    DFunLike.congr_fun hc X]
  rfl

/-- Projection onto the top line of the universal quotient extracts
a scalar that works for every highest vector of the same weight. -/
theorem top_scalar (ν : B.Weight) (u : D.U) :
    ∃ (p : D.U) (a : ℂ), B.FixesWeight (ν - R.rho) p ∧
      ∀ (M : Fibre D.U) (v : M.V), R.relations ν ≤ PBW.relations M v →
        M.d p (M.d u v) = a • v := by
  let X := R.presented ν
  let x := R.vector ν
  have hg : R.Generates ν X x := ⟨(R.presented_kernel ν).ge,R.presented_cyclic ν⟩
  obtain ⟨κ,b,ω,hb,_⟩ := R.weight_basis R.lowered hg
  obtain ⟨p,hp,hl⟩ := hb.project (ν-R.rho) (X.d u x)
  rw [R.line R.lowered R.positive_cartan hg] at hl
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hl
  have h : p*u - algebraMap ℂ D.U a ∈ R.relations ν := by
    rw [← R.presented_kernel]
    change X.d (p*u - algebraMap ℂ D.U a) x = 0
    rw [map_sub,LinearMap.sub_apply,map_mul,mul_apply_eq_comp,AlgHom.commutes,sub_eq_zero]
    exact ha.symm
  refine ⟨p,a,hp,fun L y hy ↦ ?_⟩
  have he : L.d (p*u - algebraMap ℂ D.U a) y = 0 := hy h
  rw [map_sub,LinearMap.sub_apply,map_mul,mul_apply_eq_comp,AlgHom.commutes,sub_eq_zero] at he
  exact he

theorem relations_le (hv : v ≠ 0) (h : R.relations ν ≤ PBW.relations M v)
    (k : R.relations ν ≤ PBW.relations N w) (hs : N.Simple) :
    PBW.relations M v ≤ PBW.relations N w := by
  intro u hu
  change M.d u v = 0 at hu
  change N.d u w = 0
  by_contra hn
  obtain ⟨b,hb⟩ := PBW.generates hs hn w
  obtain ⟨p,a,hp,ha⟩ := R.top_scalar ν (b*u)
  have h₁ := ha M v h
  have h₂ := ha N w k
  rw [map_mul,mul_apply_eq_comp,hu,map_zero,map_zero] at h₁
  have hh := (smul_eq_zero.mp h₁.symm).resolve_right hv
  rw [map_mul,mul_apply_eq_comp,hb,hp _ _ (R.highest_weight k),hh,zero_smul] at h₂
  exact hn (by rw [h₂,map_zero])

theorem unique_quotient (h : R.IsSimpleQuotient ν M) (k : R.IsSimpleQuotient ν N) :
    Equivalent M N := by
  obtain ⟨hs,v,hv,h,hg⟩ := h
  obtain ⟨ks,w,hw,k,kg⟩ := k
  exact PBW.cyclic_equivalent hg kg
    (le_antisymm (R.relations_le hv h k ks) (R.relations_le hw k h hs))

end Flag.Roots
end BMSZ.Counting.Continuation.AV
