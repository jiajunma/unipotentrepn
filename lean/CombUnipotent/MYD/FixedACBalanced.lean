import CombUnipotent.MYD.FixedACModel

/-!
# A row test at a single ordered signature in C and M

These types admit only one ordered signature of the required dimension.
The collision criterion therefore holds at that signature, including
when the dual partition has a repeated block starting at the third row.
-/

namespace BMSZ.Construction.FixedAC
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {z y : Signs} {V : Type*}

theorem unique_balanced (hs : oddFree s = false) (hy : Form xs s y) (hz : Form xs s z) :
    y = z := by
  have hp := hy.allowed
  have hq := hz.allowed
  simp only [RowOK,hs,Bool.false_eq_true,ite_false] at hp hq
  have hd := hy.dimension.trans hz.dimension.symm
  exact Prod.ext (by omega) (by omega)

theorem run_balanced (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hs : oddFree s = false) (hz : Form xs s z) :
    run xs s z = .injective ↔ ACGap xs (root s) := by
  rw [← run_all_forms_iff h hr]
  constructor
  · intro he y
    rw [unique_balanced hs y.property hz]
    exact he
  · exact fun he ↦ he ⟨z,hz⟩

/-- Row numbers start at one and are extended by zero. -/
def CMGap (xs : DualPart) : Prop :=
  ∀ j : ℕ, row xs (2*j+3) = row xs (2*j+6) → row xs (2*j+3) = 0

theorem run_cm (h : OrbitInput xs (root s)) (hs : s = .C ∨ s = .M)
    (hz : Form xs s z) : run xs s z = .injective ↔ CMGap xs := by
  have hr : quaternionic s = false := by rcases hs with rfl|rfl <;> rfl
  have hb : oddFree s = false := by rcases hs with rfl|rfl <;> rfl
  rw [run_balanced h hr hb hz,acGap_iff_rows h]
  rcases hs with rfl|rfl <;> rfl

theorem collision_cm (h : OrbitInput xs (root s)) (hs : s = .C ∨ s = .M) (z : Signs) :
    (∃ A B L, run xs s z = .collision A B L) ↔
      Form xs s z ∧ ∃ j : ℕ, row xs (2*j+3) = row xs (2*j+6) ∧ 0 < row xs (2*j+3) := by
  have hr : quaternionic s = false := by rcases hs with rfl|rfl <;> rfl
  rw [run_collision_iff h hr,← run_injective_iff h hr]
  by_cases hz : Form xs s z
  · rw [run_cm h hs hz]
    rw [CMGap,not_forall,and_iff_right hz]
    simp only [not_imp,Nat.pos_iff_ne_zero]
  · simp [run_nonform h hr hz,hz]

theorem labels_cm (h : OrbitInput xs (root s)) (hs : s = .C ∨ s = .M)
    (hz : Form xs s z) : Function.Injective (labelCycle h z) ↔ CMGap xs := by
  have hr : quaternionic s = false := by rcases hs with rfl|rfl <;> rfl
  rw [← run_iff_labelCycle h hr,run_cm h hs hz]

variable {h : OrbitInput xs (root s)} {f : Labels xs s z → V} {ac : V → CycleValue}

theorem image_cm (hs : s = .C ∨ s = .M) (hz : Form xs s z) (m : CycleModel h z f ac) :
    Set.InjOn ac (Set.range f) ↔ CMGap xs :=
  m.injOn_iff.trans (labels_cm h hs hz)

theorem packet_cm [Finite V] (hs : s = .C ∨ s = .M) (hz : Form xs s z)
    (m : CycleModel h z f ac) (hi : UpperInput V xs s z) :
    Function.Injective ac ↔ CMGap xs :=
  (m.injective_iff hi).trans (labels_cm h hs hz)

end BMSZ.Construction.FixedAC
