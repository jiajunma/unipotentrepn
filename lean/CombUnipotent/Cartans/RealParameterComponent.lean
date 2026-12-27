import CombUnipotent.Cartans.RealParameterIntegralRange

/-! # The parity quotient of the matrix Cartan group -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit Symbols Cartans CartanSp Roots
variable {xs : DualPart} {s : Analysis.Kind} {G : Type} [Group G]
  {T : OrbitTable G} {D : G ≃* integralPair xs s} (E : Coordinates T D)

variable {I J : Type} [Fintype I] [Fintype J]

def obstruction (s : Analysis.Kind) (I J : Type) [Fintype I] [Fintype J] :
    Cross I J →* ℂ :=
  match s with
  | .B => 1
  | .M => parity.comp (MonoidHom.snd _ _)
  | _ => parity.comp (MonoidHom.fst _ _)

theorem obstruct_sq (s : Analysis.Kind) (w : Cross I J) :
    obstruction s I J w * obstruction s I J w = 1 := by
  cases s <;> simp [obstruction]

theorem in_range_iff (v : T.ambient) :
    v ∈ T.incl.range ↔ obstruction s _ _ (E.read v) = 1 := by
  rw [in_range E]
  have hv := (E.range _).mp ⟨v,rfl⟩
  have hj (h : s = .D ∨ s = .Dstar) : parity (E.read v).1 = parity (E.read v).2 :=
    (joint_iff _).mp (hv h)
  cases s <;> simp [obstruction, badType, goodIntegral, ambient, weyl, mem_even] at hj ⊢
  all_goals exact fun h ↦ hj.symm.trans h

def doubled (s : Analysis.Kind) (I J : Type) : Prop :=
  match s with
  | .B => False
  | .M => Nonempty J
  | .D | .Dstar => Nonempty I ∧ Nonempty J
  | _ => Nonempty I

theorem nonempty_of_negative {w : SignedPerm I} (hw : parity w = -1) : Nonempty I := by
  by_contra! h
  norm_num [trivial_parity] at hw

include E in
theorem doubled_of_outside (v : T.ambient) (hv : v ∉ T.incl.range) :
    doubled s (AxisB xs s) (AxisG xs s) := by
  have ho := (mul_self_eq_one_iff.mp (obstruct_sq s (E.read v))).resolve_left
    ((in_range_iff E v).not.mp hv)
  have hj (h : s = .D ∨ s = .Dstar) : parity (E.read v).1 = parity (E.read v).2 :=
    (joint_iff _).mp ((E.range _).mp ⟨v,rfl⟩ h)
  cases s <;> norm_num [obstruction] at ho
  all_goals simp [doubled] at hj ⊢
  all_goals first
    | exact nonempty_of_negative ho
    | exact ⟨nonempty_of_negative ho, nonempty_of_negative (hj.symm.trans ho)⟩

/-- Fix just one coordinate on any nonempty block. -/
def oneFlip (I : Type) : SignedPerm I :=
  if h : Nonempty I then SignedPerm.flip (Classical.choice h) else 1

theorem oneFlip_negative (h : Nonempty I) : parity (oneFlip I) = -1 := by
  simp [oneFlip,h]

def outside (s : Analysis.Kind) (I J : Type) : Cross I J :=
  match s with
  | .B => 1
  | .M => (1,oneFlip J)
  | .D | .Dstar => (oneFlip I,oneFlip J)
  | _ => (oneFlip I,1)

theorem outside_allowed (hd : doubled s (AxisB xs s) (AxisG xs s)) :
    allowed xs s (outside s _ _) := by
  rintro (rfl|rfl) <;>
    exact (joint_iff _).mpr ((oneFlip_negative hd.1).trans (oneFlip_negative hd.2).symm)

theorem outside_negative (hd : doubled s I J) :
    obstruction s I J (outside s _ _) = -1 := by
  cases s <;> simp [doubled,obstruction,outside] at hd ⊢
  all_goals first | exact oneFlip_negative hd | exact oneFlip_negative hd.1

theorem outside_square (s : Analysis.Kind) (I J : Type) :
    outside s I J * outside s I J = 1 := by
  have hs (L : Type) : oneFlip L * oneFlip L = 1 := by
    unfold oneFlip
    split
    · exact Roots.flip_sq _
    · exact one_mul _
  cases s <;> simp [outside, hs, Prod.mk_mul_mk]

end BMSZ.Counting.RealTorus.Coherent.Signed
