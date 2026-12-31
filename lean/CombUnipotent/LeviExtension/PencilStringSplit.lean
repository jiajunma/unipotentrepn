import CombUnipotent.LeviExtension.PencilStringSum
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Split the pencil difference and factor the scalar -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (X Y : End ℂ V) (v : V)

/-- Split the pencil difference and factor the scalar. -/
theorem pencil_string_split (A : End ℂ V) (B : End ℂ V) (c : ℂ) (h : X - Y = c • (A + B)) (h0 : (Y ^ (n+1)) v = 0) : (X ^ (n+1)) v = c • ((∑ m ∈ Finset.range (n+1), (X ^ (n-m)) (A ((Y ^ m) v))) + ∑ m ∈ Finset.range (n+1), (X ^ (n-m)) (B ((Y ^ m) v))) := by
  have hsum := pencil_string_sum (n := n) (X := X) (Y := Y) (v := v)
  rw [h0, sub_zero] at hsum
  refine hsum.trans ?_
  calc
    (∑ m ∈ Finset.range (n+1), (X ^ (n-m)) ((X - Y) ((Y ^ m) v))) =
        ∑ m ∈ Finset.range (n+1),
          (c • (X ^ (n-m)) (A ((Y ^ m) v)) +
            c • (X ^ (n-m)) (B ((Y ^ m) v))) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [h]
      simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, smul_add]
    _ = c • ((∑ m ∈ Finset.range (n+1), (X ^ (n-m)) (A ((Y ^ m) v))) + ∑ m ∈ Finset.range (n+1), (X ^ (n-m)) (B ((Y ^ m) v))) := by
      rw [Finset.sum_add_distrib]
      rw [← Finset.smul_sum, ← Finset.smul_sum]
      rw [← smul_add]

end BMSZ.Theory.LeviExtension.Effective
