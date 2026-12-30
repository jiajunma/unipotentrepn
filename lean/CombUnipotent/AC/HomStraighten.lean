import CombUnipotent.AC.HomBlock
import CombUnipotent.Theory.GoodOscillatorWords

/-!
# A relative triangular spanning argument

Move a last-column letter through a word by the existing triangular
commutator lemma. Last-row letters, the diagonal corner and the smaller
block can be handled on the left.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing


open Module Theory.Paper.JAMS.Family

namespace LastBlock

variable {n : ℕ}

open Theory.GoodOscillator (prod prod_nil prod_cons commute_through zero_of_words)

/-- The two one-sided collections of discarded words suffice for spanning. -/
theorem span_last (P : Submodule ℂ (Family.linear.U (n+1))) (h1 : (1 : Family.linear.U (n+1)) ∈ P)
    (hd : ∀ i v, down i * v ∈ P)
    (hu : ∀ i v, v * up i ∈ P)
    (hc : ∀ v ∈ P, corner n * v ∈ P)
    (he : ∀ i j, ∀ v ∈ P, cell i j * v ∈ P) (x : Family.linear.U (n+1)) : x ∈ P := by
  let L := Family.linear.Lie (n+1)
  let U := Family.linear.U (n+1)
  let g : Submodule ℂ U := LinearMap.range (ι ℂ : L →ₗ⁅ℂ⁆ U).toLinearMap
  have hgen : Algebra.adjoin ℂ (g : Set U) = ⊤ := generators .linear (n+1)
  have hbr (u : U) (hu : u ∈ g) (v : U) (hv : v ∈ g) : u*v-v*u ∈ g := by
    obtain ⟨a,rfl⟩ := hu
    obtain ⟨b,rfl⟩ := hv
    exact ⟨⁅a,b⁆,gen_lie a b⟩
  have hall (k : ℕ) : ∀ xs : List g, xs.length ≤ k → prod xs ∈ P := by
    induction k with
    | zero =>
      intro xs h
      have ht := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      rwa [ht,prod_nil]
    | succ k ih =>
      rintro (_ | ⟨a,xs⟩) h
      · exact h1
      have hs : xs.length ≤ k := Nat.le_of_succ_le_succ h
      have hxs := ih xs hs
      have upper (i : Fin n) : up i * prod xs ∈ P := by
        apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff P _).mp
        intro F hF
        have hz (v : U) (hv : v ∈ P) := (P.mem_dualAnnihilator F).mp hF v hv
        let m : g := ⟨up i,entry i.castSucc (Fin.last n),rfl⟩
        have hm := commute_through hbr F k (fun ys hy ↦ hz _ (ih ys hy)) m
          (fun v ↦ hz _ (hu i v)) [] xs (by simpa)
        rw [prod_nil,one_mul] at hm
        exact hm
      have unit (i j : Fin (n+1)) : generator i j * prod xs ∈ P := by
        refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · refine Fin.lastCases (hc _ hxs) (fun b ↦ hd b _) j
        exact Fin.lastCases (upper a) (fun b ↦ he a b _ hxs) j
      obtain ⟨z,hz⟩ := a.prop
      have ha : a.val = ∑ i, ∑ j, z.val i j • generator i j := by
        rw [← hz]
        have h' := congrArg (ι ℂ : L →ₗ⁅ℂ⁆ U) (lie_expansion z)
        simp only [map_sum,map_smul] at h'
        exact h'.symm
      rw [prod_cons,ha]
      simp only [Finset.sum_mul,smul_mul_assoc]
      exact P.sum_mem fun i _ ↦ P.sum_mem fun j _ ↦ P.smul_mem _ (unit i j)
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff P x).mp
  intro F hF
  exact zero_of_words hgen F (fun xs ↦ (P.mem_dualAnnihilator F).mp hF _ (hall _ xs le_rfl)) x

end LastBlock

end BMSZ.AC.TypeA
