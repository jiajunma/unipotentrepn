import CombUnipotent.JInduction.Passage

/-! # Multiplicity-one first occurrence and j-induction -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

variable {G H : Type} [Group G] [Group H]
  {U V W X : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  {I : Type} [Fintype I]

/-- The embedding φ is the reflection subgroup and ψ gives the ambient signed
action. Both occurrences are measured on the very same polynomial algebra. -/
structure IsJ (φ : G →* H) (ψ : H →* SignedPerm I)
    (A : Representation ℂ G U) (B : Representation ℂ H V) (d : ℕ) : Prop where
  subgroup : Function.Injective φ
  ambient : Function.Injective ψ
  source_simple : A.IsIrreducible
  target_simple : B.IsIrreducible
  source_first : First (occurrence (ψ.comp φ) A) d
  target_first : First (occurrence ψ B) d
  copies : finrank ℂ (A.IntertwiningMap (B.comp φ)) = 1

namespace IsJ
variable {φ : G →* H} {ψ : H →* SignedPerm I} {A : Representation ℂ G U}
  {B : Representation ℂ H V} {C : Representation ℂ H W} {d e : ℕ}
  [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem of_positive (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (ha : A.IsIrreducible) (hb : B.IsIrreducible)
    (hf : First (occurrence (ψ.comp φ) A) d) (hg : First (occurrence ψ B) d)
    (hp : 0 < finrank ℂ (A.IntertwiningMap (B.comp φ))) : IsJ φ ψ A B d := by
  refine ⟨hφ,hψ,ha,hb,hf,hg,le_antisymm ?_ hp⟩
  have he : 0 < occurrence ψ B d := by rw [hg.at_degree]; exact Nat.one_pos
  exact (through φ A (C := (poly I d).comp ψ) hb he).trans_eq hf.at_degree

theorem induced [Finite G] [Finite H] (h : IsJ φ ψ A B d) :
    finrank ℂ ((ind φ A).IntertwiningMap B) = 1 := by
  rw [ind_coind, coind_hom, h.copies]

omit [FiniteDimensional ℂ V] in
theorem lower (h : IsJ φ ψ A B d) (hc : C.IsIrreducible)
    (hm : 0 < finrank ℂ (A.IntertwiningMap (C.comp φ))) (he : occurrence ψ C e ≠ 0) :
    d ≤ e := by
  have hh : 0 < occurrence (ψ.comp φ) A e :=
    hm.trans_le (through φ A (C := (poly I e).comp ψ) hc (Nat.pos_of_ne_zero he))
  exact h.source_first.least.2 hh.ne'

theorem unique [Finite H] (h : IsJ φ ψ A B d) (hc : C.IsIrreducible)
    (hm : 0 < finrank ℂ (A.IntertwiningMap (C.comp φ))) (he : occurrence ψ C d ≠ 0) :
    Nonempty (B.Equiv C) := by
  have hh : 0 < occurrence ψ B d := by rw [h.target_first.at_degree]; exact Nat.one_pos
  exact unique_path φ A (C := (poly I d).comp ψ) h.target_simple hc
    h.source_first.at_degree (by rw [h.copies]; exact Nat.one_pos) hm hh (Nat.pos_of_ne_zero he)

end IsJ

end BMSZ.Counting.JInduction
