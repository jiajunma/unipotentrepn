import CombUnipotent.Analysis.CartanJacobianSectionRegular

/-!
# The closed nonnegative chamber and the regular domain
-/

noncomputable section
namespace BMSZ.Analysis.Polar
open RootDensity Set

variable (R : Signature)

def ordered : Set (Coord R.rank) := {u | Antitone u ∧ ∀ i, 0 ≤ u i}

theorem ordered_closed : IsClosed (ordered R) := by
  have h : ordered R = (⋂ i, ⋂ j, ⋂ _ : i ≤ j, {u : Coord R.rank | u j ≤ u i}) ∩
      (⋂ i, {u : Coord R.rank | 0 ≤ u i}) := by
    ext u
    simp only [ordered,Antitone,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
  rw [h]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply j) (continuous_apply i)).inter
    (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))

theorem ordered_subset : ordered R ⊆ R.chamber := by
  intro u hu
  exact ⟨fun i j hij ↦ by rw [abs_of_nonneg (hu.2 j)]; exact hu.1 hij.le,fun i ↦ .inl (hu.2 i)⟩

theorem regular_iff (u : Coord R.rank) :
    u ∈ ordered R \ walls R ↔
      (∀ i j, i < j → u j < u i) ∧ ∀ i, 0 < u i := by
  constructor
  · rintro ⟨⟨h,hp⟩,hr⟩
    refine ⟨fun i j hij ↦ lt_of_le_of_ne (h hij.le) ?_,
      fun i ↦ lt_of_le_of_ne (hp i) (coord_ne hr i).symm⟩
    exact fun he ↦ abs_ne_aux hr hij (congrArg abs he.symm)
  · rintro ⟨h,hp⟩
    refine ⟨⟨fun i j hij ↦ ?_,fun i ↦ (hp i).le⟩,?_⟩
    · rcases hij.eq_or_lt with rfl|hlt
      · exact le_rfl
      · exact (h i j hlt).le
    rintro (hr|hr)
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hr
      have hi : 0 < R.rootVal u a := by
        rcases a with ⟨i,(⟨j,(_|_),k⟩|k|k)⟩
        · exact sub_pos.mpr (h _ _ (Finset.mem_Ioi.mp j.property))
        · exact add_pos (hp i) (hp j)
        · exact hp i
        · exact mul_pos (by norm_num : (0:ℝ) < 2) (hp i)
      exact hi.ne' ha
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hr
      exact (hp i).ne' hi

theorem regular_open : IsOpen (ordered R \ walls R) := by
  have h : ordered R \ walls R =
      (⋂ i, ⋂ j, ⋂ _ : i < j, {u : Coord R.rank | u j < u i}) ∩
      (⋂ i, {u : Coord R.rank | 0 < u i}) := by
    ext u
    rw [regular_iff]
    simp
  rw [h]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply j) (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i))

theorem regular_nonempty : (ordered R \ walls R).Nonempty := by
  refine ⟨fun i ↦ (R.rank : ℝ) - i.val, (regular_iff R _).mpr ⟨?_,?_⟩⟩
  · intro i j hij
    exact sub_lt_sub_left (Nat.cast_lt.mpr (show i.val < j.val from hij)) _
  · intro i
    exact sub_pos.mpr (Nat.cast_lt.mpr i.isLt)

end BMSZ.Analysis.Polar
