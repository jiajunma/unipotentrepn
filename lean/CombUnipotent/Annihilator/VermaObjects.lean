import CombUnipotent.Annihilator.AdFinite
import CombUnipotent.Annihilator.VermaGenerator
import CombUnipotent.Annihilator.VermaMonomials

/-! # Borel local finiteness for a cyclic highest weight quotient -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

variable {M : Fibre D.U} {ν : B.Weight} {v : M.V}

theorem generated_borel (h : R.Generates ν M v) : B.Rep M := by
  constructor
  · refine ⟨{v},top_unique ?_⟩
    intro x _
    obtain ⟨u,rfl⟩ := h.2 x
    exact Submodule.subset_span ⟨u,v,Finset.mem_singleton_self _,rfl⟩
  intro x
  obtain ⟨u,rfl⟩ := h.2 x
  obtain ⟨W,hw,hu⟩ := UnderAd.encloses D u
  refine ⟨W.map (PBW.onVector M v),hw.fg.map _,⟨u,hu,rfl⟩,?_⟩
  rintro X _ ⟨r,hr,rfl⟩
  let a := (ν - R.rho) (B.pr X)
  refine ⟨D.gen X.val * r - r * D.gen X.val + a • r,
    W.add_mem (hw.stable _ _ hr) (W.smul_mem a hr),?_⟩
  change M.d _ v = M.d (D.gen X.val) (M.d r v)
  rw [map_add,map_sub,map_mul,map_mul,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,mul_apply_eq_comp,mul_apply_eq_comp,R.generator_weight h.1 X,
    map_smul,sub_add_cancel]

theorem presented_belongs (μ : B.Weight) : B.Rep (R.presented μ) :=
  R.generated_borel (ν := μ) (v := R.vector μ)
    ⟨(R.presented_kernel μ).ge,R.presented_cyclic μ⟩

theorem simple_belongs (h : R.IsSimpleQuotient ν M) : B.Rep M := by
  obtain ⟨w,_,hw,hg⟩ := h.2
  exact R.generated_borel (ν := ν) (v := w) ⟨hw,hg⟩

theorem transfer_quotient {N : Fibre D.U} (h : R.IsSimpleQuotient ν M) (hs : N.Simple)
    (e : Equivalent M N) : R.IsSimpleQuotient ν N := by
  obtain ⟨v,hv,hr,hg⟩ := h.2
  obtain ⟨p,hp⟩ := e
  refine ⟨hs,p v,fun hz ↦ hv (p.injective (hz.trans (map_zero p).symm)),?_,?_⟩
  · intro u hu
    change N.d u (p v) = 0
    rw [← hp,show M.d u v = 0 from hr hu,map_zero]
  intro y
  obtain ⟨x,rfl⟩ := p.surjective y
  obtain ⟨u,rfl⟩ := hg x
  exact ⟨u,(hp u v).symm⟩

end Flag.Roots
end BMSZ.Counting.Continuation.AV
