import CombUnipotent.Cartans.SpFrames

/-! # Recovering the actual component character in either symplectic group -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

open Sum

variable {T A B G : Type} {m : Bool} {k : ℕ} {e : B ⊕ G ≃ Space T A k}

def Components (m : Bool) (A : Type) [Fintype A] : Type :=
  if m then Cover.Genuine A else ComponentChar A

def componentEquiv (m : Bool) (A : Type) [Fintype A] :
    ComponentChar A ≃ Components m A := by
  cases m
  · exact Equiv.refl _
  · exact Cover.components A

def halfOf (m : Bool) (e : B ⊕ G ≃ Space T A k) (q : SignedPerm (Space T A k))
    (i : Space T A k) : Bool :=
  residue e q i == m

theorem halfOf_periods [Fintype T] (m : Bool) (e : B ⊕ G ≃ Space T A k)
    (q : SignedPerm (Space T A k)) (d : Directions T (Fin k) (Fin 0))
    (n : Space T A k → ℤ) :
    Periods m (Directions.twiceWeight (halfOf m e q) (unitSign q) n + delta d) ↔
      Admissible m (halfOf m e q) := periods_iff ..

@[ext] structure Parameter (m : Bool) (e : B ⊕ G ≃ Space T A k) [Fintype A] where
  chart : SignedPerm (Space T A k)
  component : Components m A
  valid : Admissible m (halfOf m e chart)

namespace ParameterFrame

theorem halfOf_eq (v : ParameterFrame m e) (i : Space T A k) :
    halfOf m e v.chart i = halves m v.data i := by
  have h := v.compatible (e.symm (v.chart.π.symm i))
  rw [apply_symm_apply,apply_symm_apply] at h
  rw [halfOf,residue,← h,goodAt]
  cases m <;> simp

theorem admissible (v : ParameterFrame m e) : Admissible m (halfOf m e v.chart) := by
  constructor
  · intro t
    rw [halfOf_eq,halfOf_eq]
    rfl
  · intro j
    rw [halfOf_eq]
    rfl

def orientation (v : ParameterFrame m e) (i : A) := (v.chart⁻¹).ε (Frame.axis i)

def actual (v : ParameterFrame m e) : Split A :=
  fun i ↦ (v.data.split i).turn (v.orientation i)

variable [Fintype A]

def extract (v : ParameterFrame m e) : Parameter m e :=
  ⟨v.chart,componentEquiv m A (Split.character v.actual),v.admissible⟩

private def normalized (v : Parameter m e) : Assignment T A where
  pairs t := halfOf m e v.chart (inl (t,false))
  split i := SplitSlot.turn ((v.chart⁻¹).ε (Frame.axis i))
    ⟨halfOf m e v.chart (Frame.axis i),
      (signEquiv A).symm ((componentEquiv m A).symm v.component) i⟩

private theorem normalized_eq (v : Parameter m e) (i : Space T A k) :
    halves m (normalized v) i = halfOf m e v.chart i := by
  rcases i with ⟨t,_|_⟩|((j|r)|i)
  · rfl
  · exact v.valid.1 t
  · exact (v.valid.2 j).symm
  · exact Fin.elim0 r
  · rfl

def restore (v : Parameter m e) : ParameterFrame m e where
  chart := v.chart
  data := normalized v
  compatible i := by
    rw [goodAt,normalized_eq,halfOf,residue,symm_apply_apply,symm_apply_apply]
    cases m <;> simp

private theorem turn_turn {z : ℂ} (hz : z*z = 1) (x : SplitSlot) :
    (x.turn z).turn z = x := by
  rw [← SplitSlot.turn_mul hz hz,hz,SplitSlot.turn_one]

theorem restore_actual (v : Parameter m e) (i : A) :
    (restore v).actual i = ⟨halfOf m e v.chart (Frame.axis i),
      (signEquiv A).symm ((componentEquiv m A).symm v.component) i⟩ :=
  turn_turn ((v.chart⁻¹).sq _) _

theorem extract_restore (v : Parameter m e) : (restore v).extract = v := by
  refine Parameter.ext rfl ?_
  change componentEquiv m A (signEquiv A (fun i ↦ ((restore v).actual i).minus)) = _
  simp only [restore_actual]
  rw [apply_symm_apply,apply_symm_apply]

theorem restore_extract (v : ParameterFrame m e) : restore v.extract = v := by
  refine ParameterFrame.ext rfl (Assignment.ext (funext fun t ↦ v.halfOf_eq (inl (t,false))) ?_)
  funext i
  change SplitSlot.turn (v.orientation i)
    ⟨halfOf m e v.chart (Frame.axis i), (signEquiv A).symm ((componentEquiv m A).symm
      (componentEquiv m A (signEquiv A (fun k ↦ (v.actual k).minus)))) i⟩ = _
  rw [symm_apply_apply,symm_apply_apply,halfOf_eq]
  exact turn_turn ((v.chart⁻¹).sq _) _

def localEquiv (m : Bool) (e : B ⊕ G ≃ Space T A k) : ParameterFrame m e ≃ Parameter m e where
  toFun := extract
  invFun := restore
  left_inv := restore_extract
  right_inv := extract_restore

end ParameterFrame

end BMSZ.Counting.CartanSp
