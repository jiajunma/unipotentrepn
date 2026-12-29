import CombUnipotent.Annihilator.HighestCentralScalar
import CombUnipotent.Annihilator.VermaCoherence

/-! # Central character at every complex parameter -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall BMSZ.Theory
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

variable (ν : B.Weight)

theorem character_unique : ∃! χ, R.CharacterAt ν χ := by
  choose a ha using R.central_line ν
  have h {x y : ℂ} (e : x • R.vector ν = y • R.vector ν) : x = y :=
    smul_left_injective ℂ (R.vector_ne ν) e
  let c : TypeAPacket.Character D.U := {
    toFun := a
    map_one' := h (by rw [← ha,Subalgebra.coe_one,map_one,one_apply_eq_self,one_smul])
    map_zero' := h (by rw [← ha,Subalgebra.coe_zero,map_zero,LinearMap.zero_apply,zero_smul])
    map_mul' := fun x y ↦ h (by
      rw [← ha,Subalgebra.coe_mul,map_mul,mul_apply_eq_comp,ha,map_smul,ha,smul_smul,mul_comm])
    map_add' := fun x y ↦ h (by
      rw [← ha,Subalgebra.coe_add,map_add,LinearMap.add_apply,ha,ha,add_smul])
    commutes' := fun z ↦ h (by
      rw [← ha,Subalgebra.coe_algebraMap,AlgHom.commutes]
      rfl) }
  refine ⟨c,fun z ↦ (R.scalar_iff ν z.val (c z)).mpr (ha z),fun χ hχ ↦ ?_⟩
  exact AlgHom.ext fun z ↦ h (((R.scalar_iff ν z.val (χ z)).mp (hχ z)).symm.trans (ha z))

/-- A system constructed without the orbit criterion. -/
def canonical : Central R where
  χ μ := (R.character_unique μ).exists.choose
  on_verma μ := (R.character_unique μ).exists.choose_spec

theorem canonical_eq (c : Central R) : c.χ ν = R.canonical.χ ν :=
  (R.character_unique ν).unique (c.on_verma ν) (R.canonical.on_verma ν)

theorem centre_iff : CentreTheorem R ↔ CentreOrbits R :=
  ⟨And.right,fun h ↦ ⟨R.character_unique,h⟩⟩

end Flag.Roots

variable {R : B.Roots} {Q : R.Lattice} {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
open RealTorus.Coherent
variable (Z : Standards R Y)

theorem from_orbits (ho : CentreOrbits R) : BMSZ.LocalAssumptions.HighestCharacters Z :=
  Z.highest_characters (R.centre_iff.mpr ho)

theorem basis_from_orbits (P : Products T Y.obj) (lam : B.Weight)
    (ho : CentreOrbits R) (ha : OrbitCharacters T) :
    Nonempty (StandardBasis (R := R) (Q := Q) (P.system R.canonical.χ lam) lam Z.verma) :=
  Z.verma_basis P R.canonical lam (R.centre_iff.mpr ho) ha


end Standards
end BMSZ.Counting.Continuation.AV
