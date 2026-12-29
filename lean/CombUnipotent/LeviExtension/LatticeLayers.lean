import CombUnipotent.LeviExtension.LatticeFibre

/-! # Measuring a submodule of the inducing fibre in the auxiliary fibre -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

namespace ParameterLattice

variable (L : ParameterLattice M)

/-- Take the image of the intersection with the n-th power of the
preimage of the specified submodule, reducing in the smaller lattice. -/
def layer (n : ℕ) (U : L.fibre.Parts) : L.auxiliary.Parts where
  val := (((U.val.comap L.z.range.mkQ).map (L.z ^ n)).comap L.A.subtype).map
    L.restricted.range.mkQ
  property := (HC.projection L.restricted_respects.range).map
    ((HC.inclusion L.invariant).comap ((L.power_respects n).map
      ((HC.projection L.central.range).comap U.prop)))

theorem mem_layer (n : ℕ) (U : L.fibre.Parts) (w : L.A ⧸ L.restricted.range) :
    w ∈ (L.layer n U).val ↔
      ∃ a : L.A, (∃ x, L.z.range.mkQ x ∈ U.val ∧ (L.z ^ n) x = a.val) ∧
        L.restricted.range.mkQ a = w := Iff.rfl

theorem layer_mono (n : ℕ) : Monotone (L.layer n) := by
  intro U T h w hw
  obtain ⟨a,⟨x,hx,e⟩,rfl⟩ := (L.mem_layer n U w).mp hw
  exact (L.mem_layer n T _).mpr ⟨a,⟨x,h hx,e⟩,rfl⟩

def full : L.fibre.Parts :=
  ⟨⊤,fun _ _ _ ↦ trivial,fun _ _ _ ↦ trivial⟩

/-- The image of the ambient power intersected with the lattice. -/
def depth (n : ℕ) := L.layer n L.full

theorem depth_antitone : Antitone L.depth := by
  apply antitone_nat_of_succ_le
  intro n w hw
  obtain ⟨a,⟨x,_,e⟩,rfl⟩ := (L.mem_layer (n+1) L.full w).mp hw
  rw [pow_succ,Module.End.mul_eq_comp,LinearMap.comp_apply] at e
  exact (L.mem_layer n L.full _).mpr ⟨a,⟨L.z x,trivial,e⟩,rfl⟩

theorem depth_of_mem (n : ℕ) (a : L.A) (x : X) (h : (L.z ^ n) x = a.val) :
    L.restricted.range.mkQ a ∈ (L.depth n).val :=
  (L.mem_layer n L.full _).mpr ⟨a,⟨x,trivial,h⟩,rfl⟩

end ParameterLattice
end BMSZ.Theory.LeviExtension
