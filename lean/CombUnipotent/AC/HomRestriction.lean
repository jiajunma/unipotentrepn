import CombUnipotent.AC.HomLiftCenter
import CombUnipotent.AC.HomImage

/-!
# Substitution of any tail in a type A central character

The same representative works for all values of the leading coordinates.
All identities are on the original matrix center and use the upper Borel.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing


open Module Theory.Paper.JAMS.Family

namespace LastBlock

variable {n : ℕ}

theorem discard_value (l : Fin (n+1) → ℂ) {c : ℂ}
    (h : l (Fin.last n) - halfRoot (n+1) (Fin.last n) = c)
    {v : Family.linear.U (n+1)} (hv : v ∈ discarded n c) : topAt l v = 0 := by
  induction hv using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨a,u,rfl⟩|⟨a,u,rfl⟩|⟨u,rfl⟩
    · exact top_lower l u (Fin.castSucc_lt_last a)
    · exact top_upper l u (Fin.castSucc_lt_last a)
    rw [shiftedCorner,mul_sub,map_sub,corner,top_right,h,
      Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,map_smul,smul_eq_mul,sub_self]
  | zero => exact map_zero _
  | add _ _ _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | smul _ _ _ hx => rw [map_smul,hx,smul_zero]

theorem upper_shift (l : Fin (n+1) → ℂ) (i : Fin n) :
    l i.castSucc - halfRoot (n+1) i.castSucc + 1/2 = l i.castSucc - halfRoot n i := by
  unfold halfRoot Family.twiceRho
  simp only [Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  push_cast
  ring

theorem embed_value (l : Fin (n+1) → ℂ) (y : Center n) :
    topAt l (embed n y.val) = charAt (fun i ↦ l i.castSucc) y := by
  let F := (topAt l).comp (embed n).toLinearMap
  have hf (v : Family.linear.U n) : F v = topAt l (embed n v) := rfl
  have hu (v : Family.linear.U n) (i j : Fin n) (h : i < j) : F (v * generator i j) = 0 := by
    rw [hf,map_mul,embed_other h.ne]
    exact top_upper l _ (Fin.castSucc_lt_castSucc_iff.mpr h)
  have hd (v : Family.linear.U n) (i : Fin n) :
      F (v * generator i i) = (l i.castSucc - halfRoot n i) * F v := by
    rw [hf,hf,map_mul,embed_diagonal,mul_add,map_add,cell,top_right,mul_smul_comm,mul_one,
      map_smul,smul_eq_mul,← add_mul,upper_shift]
  have ht := read_center (fun i ↦ l i.castSucc) F hu hd y
  rw [hf,hf,map_one,top_one,mul_one] at ht
  exact ht

theorem drop_last (a : ℂ) (z : Center (n+1)) :
    ∃ y : Center n, ∀ l : Fin (n+1) → ℂ, l (Fin.last n) = a →
      charAt l z = charAt (fun i ↦ l i.castSucc) y := by
  obtain ⟨y,hy⟩ := central_representative (a - halfRoot (n+1) (Fin.last n)) z
  refine ⟨y,fun l hl ↦ ?_⟩
  have ht := discard_value l (congrArg (· - halfRoot (n+1) (Fin.last n)) hl) hy
  rw [map_sub,top_center,embed_value,sub_eq_zero] at ht
  exact ht

end LastBlock

theorem restrict_center {N n : ℕ} (hn : n ≤ N) (t : ℕ → ℂ) (x : Center N) :
    ∃ y : Center n, Restricts t x y := by
  induction hn with
  | refl =>
    refine ⟨x,fun l s h _ ↦ ?_⟩
    rw [show l = s from funext fun i ↦ h i i rfl]
  | @step m h ih =>
    obtain ⟨u,hu⟩ := LastBlock.drop_last (t m) x
    obtain ⟨y,hy⟩ := ih u
    refine ⟨y,fun l s hs ht ↦ ?_⟩
    rw [hu l (ht (Fin.last m) h)]
    exact hy _ _ (fun i j e ↦ hs i.castSucc j e) (fun i hi ↦ ht i.castSucc hi)

end BMSZ.AC.TypeA
