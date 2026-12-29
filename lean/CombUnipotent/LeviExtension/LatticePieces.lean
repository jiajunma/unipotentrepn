import CombUnipotent.LeviExtension.LatticeLayers

/-! # Testing separation one finite collection of compact types at a time -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

namespace ParameterLattice

variable (L : ParameterLattice M)

/-- Project to a finite collection of compact types containing the
given vector. The exponent may depend on that collection. Only the
action of the projection on the lattice and the parameter is needed. -/
def Pieces : Prop :=
  ∀ x : X, ∃ (P : End ℂ X) (b : ℕ), P x = x ∧ Commute P L.z ∧
    (∀ y ∈ L.A, P y ∈ L.A) ∧ ∀ y, (L.z ^ b) (P y) ∈ L.A

theorem pointwise (h : L.Pieces) (x : X) : ∃ n : ℕ, (L.z ^ n) x ∈ L.A := by
  obtain ⟨P,b,hx,_,_,hb⟩ := h x
  exact ⟨b,hx ▸ hb x⟩

theorem separates (h : L.Pieces) (w : L.A ⧸ L.restricted.range)
    (hw : ∀ n, w ∈ (L.depth n).val) : w = 0 := by
  obtain ⟨a,rfl⟩ := L.restricted.range.mkQ_surjective w
  obtain ⟨P,b,hp,hz,ha,hb⟩ := h a.val
  obtain ⟨d,⟨x,_,e⟩,eq⟩ := (L.mem_layer (b+1) L.full _).mp (hw (b+1))
  have ed : L.restricted.range.mkQ (a - d) = 0 := by rw [map_sub,eq,sub_self]
  obtain ⟨c,hc⟩ := (L.in_auxiliary_kernel _).mp ed
  have hd : P d.val = L.z ((L.z ^ b) (P x)) := by
    rw [← e]
    have hpw : P ((L.z ^ (b+1)) x) = (L.z ^ (b+1)) (P x) :=
      DFunLike.congr_fun (hz.pow_right (b+1)).eq x
    rw [hpw,pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply]
  apply (L.in_auxiliary_kernel a).mpr
  refine ⟨⟨P c.val + (L.z ^ b) (P x),L.A.add_mem (ha _ c.prop) (hb x)⟩,?_⟩
  change L.z (P c.val + (L.z ^ b) (P x)) = a.val
  change L.z c.val = a.val - d.val at hc
  have hz' : L.z (P c.val) = P (L.z c.val) := DFunLike.congr_fun hz.symm.eq c.val
  rw [map_add,hz',hc,map_sub,hp,hd,sub_add_cancel]

end ParameterLattice
end BMSZ.Theory.LeviExtension
