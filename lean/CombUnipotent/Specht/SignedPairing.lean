import CombUnipotent.Specht.SignedEmbedding

/-! # The pairing stabilizer and its sign in even dimension -/

noncomputable section

namespace BMSZ.Counting.Matching
open Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv Paired SignedPerm
variable {I : Type} (e : Doubled I ≃ Fin n)

theorem inclusion_flip [DecidableEq I] (i : I) :
    inclusion e (SignedPerm.flip i) = Equiv.swap (e (i,false)) (e (i,true)) := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective x
  rw [inclusion_apply]
  by_cases hj : j = i
  · subst j
    cases b <;> norm_num [point,SignedPerm.flip]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hj]) (by simp [hj])]
    simp [point,SignedPerm.flip,hj]

theorem inclusion_pair (s : Perm I) : signC (inclusion e (permute s)) = 1 := by
  apply even_sign (standard e) (fun k ↦ (e.symm k).2 = false)
  · intro k
    obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective k
    rw [standard_apply]
    simp
  · intro k
    obtain ⟨x,rfl⟩ := e.surjective k
    simp [inclusion_apply,point]
  · intro k
    exact DFunLike.congr_fun ((mem_wreath _ _).mp (mem_standard e (permute s))).symm k

theorem inclusion_sign [Fintype I] (g : SignedPerm I) :
    signC (inclusion e g) = parity g := by
  refine generated (fun h ↦ signC (inclusion e h) = parity h) ?_ ?_ g
  · intro s; rw [inclusion_pair,parity_permute]
  · intro x i hx
    rw [map_mul,map_mul,map_mul,hx,parity_flip,inclusion_flip]
    have hn : e (i,false) ≠ e (i,true) := by simp
    simp [signC_def,Perm.sign_swap hn]

/-- A permutation commuting with the fixed matching permutes the pairs
and in each pair either preserves or reverses the two positions. -/
theorem inclusion_surjective [Finite I] (g : Perm (Fin n)) (hg : g ∈ wreath (standard e)) :
    ∃ x : SignedPerm I, inclusion e x = g := by
  let r : I → Doubled I := fun i ↦ e.symm (g (e (i,false)))
  have hf (i) : g (e (i,false)) = e (r i) := (e.apply_symm_apply _).symm
  have ht (i) : g (e (i,true)) = e ((r i).1,!(r i).2) := by
    have h := DFunLike.congr_fun ((mem_wreath _ _).mp hg) (e (i,false))
    rw [Perm.mul_apply,Perm.mul_apply,standard_apply,hf,standard_apply] at h
    exact h.symm
  have hi : Function.Injective (fun i ↦ (r i).1) := by
    intro i j he
    by_cases h : (r i).2 = (r j).2
    · have hx := (hf i).trans ((congrArg e (Prod.ext he h)).trans (hf j).symm)
      exact congrArg Prod.fst (e.injective (g.injective hx))
    · have hz : (r i).2 = !(r j).2 := by
        cases ha : (r i).2 <;> cases hb : (r j).2 <;> simp_all only [not_true_eq_false,
          Bool.not_true,Bool.not_false]
      have hx := (hf i).trans ((congrArg e (show r i = ((r j).1,!(r j).2) from
        Prod.ext he hz)).trans (ht j).symm)
      exact congrArg Prod.fst (e.injective (g.injective hx))
  let x : SignedPerm I :=
    ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi),
      fun i ↦ if (r i).2 then -1 else 1,fun _ ↦ by split <;> simp⟩
  refine ⟨x,Equiv.ext fun k ↦ ?_⟩
  obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective k
  rw [inclusion_apply]
  cases b
  · rw [hf]
    rcases he : r i with ⟨j,_|_⟩ <;> norm_num [point,x,he]
  · rw [ht]
    rcases he : r i with ⟨j,_|_⟩ <;> norm_num [point,x,he]

def wreathEquiv [Finite I] : SignedPerm I ≃* wreath (standard e) :=
  MulEquiv.ofBijective ((inclusion e).codRestrict _ (mem_standard e)) ⟨by
    exact fun _ _ he ↦ inclusion_injective e (congrArg Subtype.val he),by
    intro g
    obtain ⟨x,hx⟩ := inclusion_surjective e g.val g.prop
    exact ⟨x,Subtype.ext hx⟩⟩

theorem wreath_parity [Fintype I] (g : SignedPerm I) :
    epsilon (standard e) (wreathEquiv e g) = parity g := inclusion_sign e g

end BMSZ.Counting.Matching
