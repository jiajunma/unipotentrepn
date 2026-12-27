import CombUnipotent.Analysis.SharpChamber

/-! # The first coordinate of each chamber and simultaneous translations -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

open Finset
variable {S T : Signature}
  {x u : Coord S.rank} {y v : Coord T.rank}

theorem abs_add (hx : x ∈ ordered S) (hu : u ∈ ordered S) (i : Fin S.rank) :
    |(x+u) i| = |x i| + |u i| := by
  simp only [Pi.add_apply,abs_of_nonneg (hx.2 i),abs_of_nonneg (hu.2 i),
    abs_of_nonneg (add_nonneg (hx.2 i) (hu.2 i))]

theorem mass_add (hx : x ∈ ordered S) (hu : u ∈ ordered S) : mass (x+u) = mass x + mass u := by
  simp only [mass,abs_add hx hu,sum_add_distrib]

theorem moment_add (hx : x ∈ ordered S) (hu : u ∈ ordered S) :
    moment (x+u) = moment x + moment u := by
  simp only [moment,abs_add hx hu,mul_add,sum_add_distrib]

theorem mixed_add (hx : x ∈ ordered S) (hu : u ∈ ordered S)
    (hy : y ∈ ordered T) (hv : v ∈ ordered T) :
    mixed x y + mixed u v ≤ mixed (x+u) (y+v) := by
  unfold mixed
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  rw [abs_add hx hu,abs_add hy hv]
  exact le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
    (add_le_add (min_le_right _ _) (min_le_right _ _))

def axis (S : Signature) (c : ℝ) : Coord S.rank := fun i ↦ if i.val = 0 then c else 0

theorem axis_ordered (S : Signature) {c : ℝ} (hc : 0 ≤ c) : axis S c ∈ ordered S := by
  constructor
  · intro i j hij
    by_cases hj : j.val = 0
    · have hi : i.val = 0 := Nat.eq_zero_of_le_zero (hj ▸ (show i.val ≤ j.val from hij))
      simp [axis,hi,hj]
    · simp [axis,hj]
      split <;> simp [hc]
  · intro i
    unfold axis
    split <;> simp [hc]

theorem moment_axis (S : Signature) (c : ℝ) : moment (axis S c) = 0 := by
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i.val = 0 <;> simp [axis,hi]

theorem axis_zero (S : Signature) : axis S 0 = 0 := by ext; simp [axis]

theorem mass_axis (S : Signature) {c : ℝ} (hc : 0 ≤ c) (hs : S.rank = 0 → c = 0) :
    mass (axis S c) = c := by
  by_cases h : S.rank = 0
  · simp [hs h,axis_zero,mass]
  · let i : Fin S.rank := ⟨0,Nat.pos_of_ne_zero h⟩
    rw [mass,sum_eq_single_of_mem i (mem_univ i)]
    · simp [axis,i,abs_of_nonneg hc]
    · intro j _ hj
      simp [axis,show j.val ≠ 0 from fun h ↦ hj (Fin.ext h)]

theorem mixed_axis (S T : Signature) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : S.rank = 0 → c = 0) (ht : T.rank = 0 → d = 0) :
    min c d ≤ mixed (axis S c) (axis T d) := by
  have h (x : Coord S.rank) (y : Coord T.rank) : 0 ≤ mixed x y :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ le_min (abs_nonneg _) (abs_nonneg _)
  by_cases hS : S.rank = 0
  · exact (min_le_left _ _).trans ((hs hS).le.trans (h _ _))
  by_cases hT : T.rank = 0
  · exact (min_le_right _ _).trans ((ht hT).le.trans (h _ _))
  let i : Fin S.rank := ⟨0,Nat.pos_of_ne_zero hS⟩
  let j : Fin T.rank := ⟨0,Nat.pos_of_ne_zero hT⟩
  unfold mixed
  refine le_trans ?_ (single_le_sum (fun _ _ ↦ sum_nonneg fun _ _ ↦
    le_min (abs_nonneg _) (abs_nonneg _)) (mem_univ i))
  refine le_trans ?_ (single_le_sum (fun _ _ ↦ le_min (abs_nonneg _) (abs_nonneg _)) (mem_univ j))
  simp [axis,i,j,abs_of_nonneg hc,abs_of_nonneg hd]

end BMSZ.Analysis.Sharp
