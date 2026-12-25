import CombUnipotent.Orbit.HalfColumns
import CombUnipotent.Orbit.RealClasses

/-! # Recognizing even rows from the ranks and the canonical flag -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap HalfFlag ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {xs : DualPart}

/-- All row lengths are even. In a classical orthogonal partition
this implies the very even condition, allowing the empty partition. -/
def EvenRows (xs : DualPart) := ∀ i : ℕ, xs.getD (2*i) 0 = xs.getD (2*i+1) 0

theorem evenRows_iff (hs : xs.SortedGE) :
    EvenRows xs ↔ ∀ r, width xs r % 2 = 0 := by
  constructor
  · intro h r
    let i := width xs r / 2
    have he : 2*i < width xs r ↔ 2*i+1 < width xs r := by rw [width_iff hs,width_iff hs,h]
    dsimp only [i] at he
    omega
  · intro h i
    have he (r) : r < xs.getD (2*i) 0 ↔ r < xs.getD (2*i+1) 0 := by
      rw [← width_iff hs,← width_iff hs]
      have := h r
      omega
    have ha := he (xs.getD (2*i) 0)
    have hb := he (xs.getD (2*i+1) 0)
    omega

theorem EvenRows.doubled (h : EvenRows xs) (hc : HasColumns T xs) :
    ∃ b : DualPart, b.SortedGE ∧ HasColumns T (glRaw [] b) := by
  obtain ⟨l,hl⟩ := HalfFlag.nilpotent hc.nilpotent
  have hs := jordan_sorted (block T) l
  refine ⟨_,hs,of_height hc.nilpotent fun i ↦ ?_⟩
  have he : (jordanColumns (block T) l).getD (i/2) 0 = column T i := by
    rw [nilpotent_column hl,column_block,← hc.height,← hc.height]
    rcases Nat.mod_two_eq_zero_or_one i with hi|hi
    · rw [← h,show 2*(i/2) = i by omega]
    · rw [show 2*(i/2)+1 = i by omega]
  exact (congrArg (fun j ↦ (glRaw [] (jordanColumns (block T) l)).getD j 0)
    (show i = 2*(i/2)+i%2 by omega)).trans ((repeated hs _ (by omega)).trans he)

theorem EvenRows.centralizer (h : EvenRows xs) (hc : HasColumns T xs) (ht : T ∈ C.g)
    {f : V ≃ₗ[ℂ] V} (hf : f ∈ C.isometryGroup) (hg : ∀ x, T (f x) = f (T x)) :
    LinearMap.det f.toLinearMap = 1 := by
  obtain ⟨_,hs,hb⟩ := h.doubled hc
  exact det_centralizer ht hb hs hf hg

theorem odd_row (h : ¬EvenRows xs) (hc : HasColumns T xs) {l : ℕ} (hl : T^l = 0) :
    ∃ i : Fin l, Even i.val ∧ column T (i.val+1) < column T i.val := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  rw [hc.height,hc.height] at hi
  have he := lt_of_le_of_ne (column_antitone T (Nat.le_succ (2*i))) (Ne.symm hi)
  have hh : 2*i < l := by
    by_contra! hn
    have hz : column T (2*i) = 0 := by
      rw [column,pow_eq_zero_of_le hn hl,range_zero,inf_bot_eq,finrank_bot]
    omega
  exact ⟨⟨_,hh⟩,even_two_mul i,he⟩

end BMSZ.Orbit
