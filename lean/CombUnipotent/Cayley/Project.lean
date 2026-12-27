import CombUnipotent.Cayley.Primitive

/-! # Canonical projection of highest vectors onto the sl₂ invariants -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Action

variable (p : Action V)

theorem stable (v : V) (e : v ∈ ker p.E) : p.H v ∈ ker p.E := by
  have h := p.he v
  rw [mem_ker.mp e,map_zero,zero_sub,smul_zero,neg_eq_zero] at h
  exact h

def weight : Module.End ℂ (ker p.E) := p.H.restrict p.stable

theorem in_range {v : V} (e : p.E v = 0) : p.H v ∈ range p.E :=
  ⟨p.F v,by rw [← p.ef,e,map_zero,sub_zero]⟩

variable [FiniteDimensional ℂ V]

theorem disjoint : Disjoint (range p.weight) (ker p.weight) := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨x,rfl⟩ h
  exact Subtype.ext (p.trivial (congrArg Subtype.val (mem_ker.mp h))
    (p.weight x).prop (p.in_range x.prop))

theorem decompose : range p.weight ⊔ ker p.weight = ⊤ := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (range p.weight) (ker p.weight)
  rw [p.disjoint.eq_bot,finrank_bot,add_zero,finrank_range_add_finrank_ker] at h
  exact Submodule.eq_top_of_finrank_eq h

/-- A highest vector has a unique invariant representative modulo E W.
This proof uses only rank-nullity and nilpotence, without complete reducibility. -/
theorem project {v : V} (hv : p.E v = 0) :
    ∃ w : V, p.H w = 0 ∧ p.E w = 0 ∧ p.F w = 0 ∧ v - w ∈ range p.E := by
  have h : (⟨v,hv⟩ : ker p.E) ∈ range p.weight ⊔ ker p.weight :=
    p.decompose.symm ▸ Submodule.mem_top
  obtain ⟨_,⟨x,rfl⟩,w,hw,he⟩ := Submodule.mem_sup.mp h
  have h₀ : p.H w = 0 := congrArg Subtype.val (mem_ker.mp hw)
  refine ⟨w,h₀,w.prop,p.invariant h₀ w.prop,?_⟩
  have h₁ : p.H x + w.val = v := congrArg Subtype.val he
  rw [← h₁,add_sub_cancel_right]
  exact p.in_range x.prop

theorem unique {v w : V} (hv : p.H v = 0) (ev : p.E v = 0)
    (hw : p.H w = 0) (ew : p.E w = 0) (h : v - w ∈ range p.E) : v = w :=
  sub_eq_zero.mp (p.trivial (by rw [map_sub,hv,hw,sub_self])
    (by rw [map_sub,ev,ew,sub_self]) h)

end Action

end BMSZ.Cayley
