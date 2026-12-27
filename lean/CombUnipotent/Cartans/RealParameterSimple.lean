import CombUnipotent.Cartans.RealParameterSteps

/-! # Simple roots of a signed permutation group in any chosen order -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Roots Dynkin
variable {I : Type} {n : ℕ} (e : Fin n ≃ I) [DecidableEq I]

def Simple (d : Dynkin) (w : SignedPerm I) : Prop :=
  (∃ i j : Fin n, i.val + 1 = j.val ∧ w = permute (swap (e i) (e j))) ∨
  (axes d ∧ ∃ i : Fin n, i.val + 1 = n ∧ w = SignedPerm.flip (e i)) ∨
  (d = D ∧ ∃ i j : Fin n, i.val + 1 = j.val ∧ j.val + 1 = n ∧ w = plus (e i) (e j))

theorem simple_reflection {d : Dynkin} {w : SignedPerm I} (h : Simple e d w) :
    Reflection d w := by
  rcases h with ⟨i,j,h,rfl⟩|⟨ha,i,_,rfl⟩|⟨rfl,i,j,h,_,rfl⟩
  · exact Or.inl ⟨_,_,e.injective.ne (by omega),rfl⟩
  · exact Or.inr (Or.inr ⟨ha,_,rfl⟩)
  · exact Or.inr (Or.inl ⟨by decide,_,_,e.injective.ne (by omega),rfl⟩)

theorem ordered_swap (i j : Fin n) :
    e.permCongrHom (swap i j) = swap (e i) (e j) := by
  ext x
  obtain ⟨k,rfl⟩ := e.surjective x
  change e.permCongr (swap i j) (e k) = _
  rw [Equiv.permCongr_apply, symm_apply_apply]
  by_cases hi : k = i
  · simp [hi]
  by_cases hj : k = j
  · simp [hj]
  rw [swap_apply_of_ne_of_ne hi hj, swap_apply_of_ne_of_ne (e.injective.ne hi)
    (e.injective.ne hj)]

variable {d : Dynkin} (K : Subgroup (SignedPerm I)) (h : ∀ u, Simple e d u → u ∈ K)
include h

theorem all_perms (p : Perm I) : permute p ∈ K := by
  obtain ⟨q,rfl⟩ := e.permCongrHom.surjective p
  cases n with
  | zero =>
    rw [Subsingleton.elim q (1 : Perm (Fin 0)),map_one,map_one]
    exact K.one_mem
  | succ n =>
    let U := K.toSubmonoid.comap (permute.comp e.permCongrHom.toMonoidHom)
    suffices ⊤ ≤ U from this (Submonoid.mem_top q)
    rw [← Perm.mclosure_swap_castSucc_succ n, Submonoid.closure_le]
    rintro _ ⟨i,rfl⟩
    change permute (e.permCongrHom (swap i.castSucc i.succ)) ∈ K
    rw [ordered_swap]
    exact h _ (Or.inl ⟨i.castSucc,i.succ,rfl,rfl⟩)

end BMSZ.Counting.RealTorus.Coherent.Signed
