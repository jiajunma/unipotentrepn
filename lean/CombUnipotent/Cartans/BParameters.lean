import CombUnipotent.Cartans.BPeriods

/-! # Admissible coordinate identifications and the character at the base weight -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Sum

variable {T A S R B G : Type} {e : B ⊕ G ≃ Axes T A S R}

/-- Integral or half-integral residue on a Cartan axis, determined by ξ. -/
def residue (e : B ⊕ G ≃ Axes T A S R) (q : SignedPerm (Axes T A S R)) (i : Axes T A S R) :=
  (e.symm (q.π.symm i)).isRight

/-- The orientation sign of ξ at the indicated target coordinate. -/
def unitSign {K : Type} (q : SignedPerm K) (i : K) : ℤˣ :=
  if (q⁻¹).ε i = -1 then -1 else 1

theorem unitSign_val {K : Type} (q : SignedPerm K) (i : K) :
    ((unitSign q i).val : ℂ) = (q⁻¹).ε i := by
  rcases (q⁻¹).signs i with h|h <;> norm_num [unitSign,h]

/-- The remaining data after the differential of Definition 4.2 and extension
from the identity component have been reduced to circle periods and split signs. -/
@[ext] structure LocalParameter (e : B ⊕ G ≃ Axes T A S R) where
  chart : SignedPerm (Axes T A S R)
  component : ComponentChar A
  valid : Directions.Colors (residue e chart)

theorem admissible_iff [Fintype S] [Fintype R] (e : B ⊕ G ≃ Axes T A S R)
    (q : SignedPerm (Axes T A S R)) (d : Directions T S R) (n : Axes T A S R → ℤ) :
    Directions.Periods (Directions.twiceWeight (residue e q) (unitSign q) n + d.twiceDelta) ↔
      Directions.Colors (residue e q) :=
  d.periods_iff _ _ _

namespace Frame

theorem residue_eq (v : Frame e) (i : Axes T A S R) :
    residue e v.chart i = v.data.goodAt i := by
  have h := v.compatible (e.symm (v.chart.π.symm i))
  rw [apply_symm_apply,apply_symm_apply] at h
  exact h.symm

theorem residue_colors (v : Frame e) : Directions.Colors (residue e v.chart) := by
  constructor
  · intro t
    rw [residue_eq,residue_eq]
    rfl
  · intro k
    rw [residue_eq]
    rfl

variable [Fintype A]

def extract (v : Frame e) : LocalParameter e :=
  ⟨v.chart,Split.character v.actual,v.residue_colors⟩

private def normalized (v : LocalParameter e) : Assignment T A where
  pairs t := residue e v.chart (inl (t,false))
  split i := SplitSlot.turn ((v.chart⁻¹).ε (axis i))
    ⟨residue e v.chart (axis i),(signEquiv A).symm v.component i⟩

private theorem normalized_eq (v : LocalParameter e) (i : Axes T A S R) :
    (normalized v).goodAt i = residue e v.chart i := by
  rcases i with ⟨t,_|_⟩|(k|i)
  · rfl
  · exact v.valid.1 t
  · exact (v.valid.2 k).symm
  · rfl

def restore (v : LocalParameter e) : Frame e where
  chart := v.chart
  data := normalized v
  compatible i := by rw [normalized_eq,residue,symm_apply_apply,symm_apply_apply]

private theorem turn_turn {z : ℂ} (hz : z*z = 1) (x : SplitSlot) :
    (x.turn z).turn z = x := by
  rw [← SplitSlot.turn_mul hz hz,hz,SplitSlot.turn_one]

theorem restore_actual (v : LocalParameter e) (i : A) :
    (restore v).actual i = ⟨residue e v.chart (axis i),(signEquiv A).symm v.component i⟩ :=
  turn_turn ((v.chart⁻¹).sq _) _

theorem extract_restore (v : LocalParameter e) : (restore v).extract = v := by
  refine LocalParameter.ext rfl ?_
  change signEquiv A (fun i ↦ ((restore v).actual i).minus) = _
  simp only [restore_actual]
  exact (signEquiv A).apply_symm_apply v.component

theorem restore_extract (v : Frame e) : restore v.extract = v := by
  refine Frame.ext rfl (Assignment.ext (funext fun t ↦ v.residue_eq (inl (t,false))) ?_)
  funext i
  change SplitSlot.turn (v.orientation i)
    ⟨residue e v.chart (axis i), (signEquiv A).symm
      (signEquiv A (fun k ↦ (v.actual k).minus)) i⟩ = _
  rw [symm_apply_apply,residue_eq]
  exact turn_turn ((v.chart⁻¹).sq _) _

/-- The finite choices are exactly the admissible ξ and the split character Γν.
The signed orientation correction changes neither their number nor their labels. -/
def localEquiv (e : B ⊕ G ≃ Axes T A S R) : Frame e ≃ LocalParameter e where
  toFun := extract
  invFun := restore
  left_inv := restore_extract
  right_inv := extract_restore

end Frame

end BMSZ.Counting.CartanB
