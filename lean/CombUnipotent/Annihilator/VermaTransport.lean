import CombUnipotent.Annihilator.VermaMonomials
import CombUnipotent.Annihilator.LowerFromBasis
import CombUnipotent.Annihilator.HighestLine
import CombUnipotent.Annihilator.ChamberDirection
import CombUnipotent.Annihilator.CyclicEquivalence

/-! # Changing the realization or highest generator of a Verma module -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


theorem lowered_pbw : R.Lowered := R.lowered_of_basis R.verma_pbw

variable {ν : B.Weight} {M N : Fibre D.U} {v w : M.V} {t : N.V}

theorem rescale (h : R.Generates ν M v) (k : R.Generates ν M w) (hw : w ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ w = a • v ∧ ∀ s, R.lowerVector M w s = a • R.lowerVector M v s := by
  have he := R.highest_weight k.1
  rw [R.line R.lowered_pbw R.positive_cartan h] at he
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp he
  refine ⟨a,fun hz ↦ hw (ha.symm.trans (by rw [hz,zero_smul])),ha.symm,fun s ↦ ?_⟩
  rw [← ha,lowerVector,lowerVector,map_smul]

theorem transport (hk : PBW.relations M v = R.relations ν)
    (hc : ∀ x, ∃ u, M.d u v = x) (hk' : PBW.relations N t = R.relations ν)
    (hc' : ∀ x, ∃ u, N.d u t = x) :
    ∃! e : M.V ≃ₗ[ℂ] N.V, e v = t ∧ (∀ u x, e (M.d u x) = N.d u (e x)) ∧
      ∀ s, e (R.lowerVector M v s) = R.lowerVector N t s := by
  let f := PBW.onVector M v
  let g := PBW.onVector N t
  have he : LinearMap.ker f = LinearMap.ker g := by
    ext u
    exact SetLike.ext_iff.mp (hk.trans hk'.symm) u
  let p := f.quotKerEquivOfSurjective hc
  let q := g.quotKerEquivOfSurjective hc'
  let e := (p.symm.trans (Submodule.quotEquivOfEq _ _ he)).trans q
  have hu (u : D.U) : e (M.d u v) = N.d u t := by
    change q ((Submodule.quotEquivOfEq _ _ he) (p.symm (f u))) = g u
    rw [show f u = p (Submodule.Quotient.mk u) from rfl,LinearEquiv.symm_apply_apply,
      Submodule.quotEquivOfEq_mk]
    rfl
  refine ⟨e,⟨by simpa using hu 1,?_,fun s ↦ hu (word R.lower s.toList)⟩,?_⟩
  · intro u x
    obtain ⟨a,rfl⟩ := hc x
    rw [hu]
    simpa only [map_mul,mul_apply_eq_comp] using hu (u*a)
  rintro d ⟨hd,hd',_⟩
  apply LinearEquiv.ext
  intro x
  obtain ⟨a,rfl⟩ := hc x
  rw [hd',hd,hu]

end Flag.Roots
end BMSZ.Counting.Continuation.AV
