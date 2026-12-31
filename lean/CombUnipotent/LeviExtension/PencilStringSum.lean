import CombUnipotent.LeviExtension.PencilStringEntry
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Telescope the pencil path to obtain the finite difference sum -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (X Y : End ℂ V) (v : V)

/-- Telescope the pencil path to obtain the finite difference sum. -/
theorem pencil_string_sum : (X ^ (n+1)) v - (Y ^ (n+1)) v = ∑ m ∈ Finset.range (n+1), (X ^ (n-m)) ((X - Y) ((Y ^ m) v)) := by
  classical
  let f : ℕ → V := fun m => (X ^ (n+1-m)) ((Y ^ m) v)
  have htele : (∑ m ∈ Finset.range (n+1), (f m - f (m+1))) = f 0 - f (n+1) :=
    Finset.sum_range_sub' f (n+1)
  have hf0 : f 0 = (X ^ (n+1)) v := by
    simp [f]
  have hfn : f (n+1) = (Y ^ (n+1)) v := by
    simp [f]
  have hsum : (∑ m ∈ Finset.range (n+1), (f m - f (m+1))) =
      ∑ m ∈ Finset.range (n+1), (X ^ (n-m)) ((X - Y) ((Y ^ m) v)) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    simpa [f] using (pencil_string_entry (X := X) (Y := Y) (v := v) m hm')
  calc
    (X ^ (n+1)) v - (Y ^ (n+1)) v = f 0 - f (n+1) := by
      rw [hf0, hfn]
    _ = ∑ m ∈ Finset.range (n+1), (f m - f (m+1)) := htele.symm
    _ = ∑ m ∈ Finset.range (n+1), (X ^ (n-m)) ((X - Y) ((Y ^ m) v)) := hsum

end BMSZ.Theory.LeviExtension.Effective
