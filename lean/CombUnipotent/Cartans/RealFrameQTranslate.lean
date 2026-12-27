import CombUnipotent.Cartans.RealFrameQCommonSign

/-! # Cross translation on the original subgroup and the exact parity restriction in D* -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealMatrix Standard Regular
open CartanB.Langlands.Chamber (Plane)
variable {t s r n : ℕ} {T K L B G : Type} [Group L]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {M : Model T K L t s r} {e : B ⊕ G ≃ Axis T K} {o : I t s r ≃ Fin n}

namespace Marked
variable (x : Marked C M e o) (w : CartanSp.Cross B G)

def translated : Marked C M e o :=
  ⟨x.group,x.place,(cross_unique w x.param).exists.choose⟩

theorem character_rule : Cross w x.param (x.translated w).param :=
  (cross_unique w x.param).exists.choose_spec

theorem read_translated : (x.translated w).read = x.read * (block e w)⁻¹ := by
  apply (chart M.a M.b).injective
  rw [← map_inv,chart_block,chart_read,chart_read,map_inv]
  exact (x.character_rule w).1

theorem identity : x.translated 1 = x := by
  refine congrArg (Marked.mk x.group x.place) (Param.ext ?_)
  exact (x.character_rule 1).1.trans (by rw [map_one,inv_one,mul_one])

theorem composition (v : CartanSp.Cross B G) :
    (x.translated w).translated v = x.translated (v*w) := by
  refine congrArg (Marked.mk x.group x.place) (Param.ext ?_)
  refine ((x.translated w).character_rule v).1.trans (Eq.trans ?_ (x.character_rule (v*w)).1.symm)
  rw [(x.character_rule w).1,map_mul,mul_inv_rev,mul_assoc]

variable {a : T ≃ Fin t} {e' : B ⊕ G ≃ Axis T (Fin s)} {p : I t s 0 ≃ Fin n}

theorem oriented_iff [Fintype T] [Fintype B] [Fintype G] [FiniteDimensional ℂ V]
    (y : Marked C (modelD a s) e' p) (h : y.preferred) :
    (y.translated w).preferred ↔ w ∈ Wreath.joint B G := by
  rw [preferred_iff,read_translated,map_mul,y.preferred_iff.mp h,one_mul,Wreath.parity_inv]
  change parity (rename e' (Roots.blocks w)) = 1 ↔ _
  rw [parity_rename]
  rfl

end Marked

end BMSZ.Counting.CartanQ.Langlands
