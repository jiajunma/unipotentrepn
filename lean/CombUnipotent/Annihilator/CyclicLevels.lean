import CombUnipotent.Annihilator.CyclicLift
import CombUnipotent.Annihilator.NormalImages

/-! # Surjectivity of the symbol lift in bounded degree -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.PBW
open BMSZ.Theory.MixedBound BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Module MvPolynomial Wall
open scoped Classical Pointwise

namespace Cyclic
variable {R : Type} [Ring R] [Algebra ℂ R] (B : Filtered R)
    (M : Fibre R) (v : M.V)

theorem level_value (n k : ℕ) (hk : k ≤ n) (x : (B.V ^ k : Submodule ℂ R)) :
    lift B M v n (principal B ⊥ k x) =
      onVector M v x.val - previous B M v k (onVector M v x.val) := by
  rw [lift,LinearMap.sum_apply,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · change onVector M v (if k+1 = k+1 then x.val else 0) -
      previous B M v k (onVector M v (if k+1 = k+1 then x.val else 0)) = _
    rw [ite_eq_left rfl]
  intro j _ hj
  change onVector M v (if j+1 = k+1 then x.val else 0) -
    previous B M v j (onVector M v (if j+1 = k+1 then x.val else 0)) = 0
  rw [ite_eq_right (mt Nat.succ.inj hj),map_zero,map_zero,sub_zero]

theorem before_le (n k : ℕ) (hk : k ≤ n+1) :
    before B M v k ≤ (truncation B ⊥ k).map (lift B M v n) := by
  induction k with
  | zero =>
    change (⊥ : Submodule ℂ R).map (onVector M v) ≤ _
    rw [Submodule.map_bot]
    exact bot_le
  | succ k ih =>
    rintro _ ⟨x,hx,rfl⟩
    have e := level_value B M v n k (by omega) ⟨x,hx⟩
    have ht : principal B ⊥ k ⟨x,hx⟩ ∈ truncation B ⊥ (k+1) := by
      rw [truncation]
      exact Submodule.mem_sup_right ⟨_,rfl⟩
    have hp := ih (by omega) (in_before B M v k (onVector M v x))
    obtain ⟨y,hy,he⟩ := hp
    refine ⟨principal B ⊥ k ⟨x,hx⟩ + y,Submodule.add_mem _ ht ?_,?_⟩
    · rw [truncation]
      exact Submodule.mem_sup_left hy
    rw [map_add,e,he,sub_add_cancel]

def finiteMap {r : ℕ} (b : Basis (Fin r) ℂ (Module.End ℂ B.V)) (n : ℕ) :=
  (lift B M v n).comp (on_coordinates B ⊥ b.coord)

theorem spans {r : ℕ} (b : Basis (Fin r) ℂ (Module.End ℂ B.V)) (n : ℕ) :
    (B.V ^ n).map (onVector M v) ≤ NormalImages.pieces (finiteMap B M v b n) n := by
  refine (before_le B M v n (n+1) le_rfl).trans ?_
  apply Submodule.map_le_iff_le_comap.mpr
  apply test_truncation B ⊥ b n
  intro m hm
  exact Submodule.subset_span ⟨m,hm,rfl⟩

end Cyclic
end BMSZ.Counting.Continuation.AV.PBW
