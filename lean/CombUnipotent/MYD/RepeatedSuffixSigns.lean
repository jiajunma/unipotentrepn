import CombUnipotent.MYD.SharpTailRecovery
import CombUnipotent.MYD.OrthogonalBase

/-! # Twists on arbitrary suffixes in the two comparisons of Lemma 11.10 -/

namespace DualPart.RepeatedSuffix

/-- The two determinant twists exchange roles after two new rows. -/
def sign (a : Bool) (E : ILS) : ILS :=
  if a then E.twistBD 1 (-1) else E.twistBD (-1) 1

/-- The CM twist on an orthogonal suffix shifted by one row. -/
def rot (j : ℤ) (E : ILS) : ILS := E.mapIdx fun i z ↦ ILS.charTwistCMRow j (i+1) z

/-- The same character after two additional shifts. -/
def far (E : ILS) : ILS := E.mapIdx fun i z ↦ ILS.charTwistCMRow 1 (i+3) z

abbrev near := rot 1

@[simp] theorem sign_twice (a : Bool) (E : ILS) : sign a (sign a E) = E := by
  cases a
  · exact E.twistBD_involutive _ _ (.inr rfl) (.inl rfl)
  · exact E.twistBD_involutive _ _ (.inl rfl) (.inr rfl)

theorem sign_comm (E : ILS) :
    sign false (sign true E) = sign true (sign false E) := by
  simp only [sign, Bool.false_eq_true, ↓reduceIte, ILS.twistBD, List.mapIdx_mapIdx]
  congr 1
  funext i z
  simp only [Function.comp_apply, ILS.twistBDRow]
  split
  · rfl
  simp only [Prod.mk.injEq]
  constructor <;> ring

theorem shift (a : Bool) (u v : ℤ × ℤ) (E : ILS) :
    sign a (u :: v :: E) =
      (if a then (u.1,-u.2) else (-u.1,u.2)) :: v :: sign (!a) E := by
  cases a <;> simp [sign, ILS.twistBD, List.mapIdx_cons, ILS.twistBDRow] <;>
    congr 1 <;> funext i z <;>
    rw [show (i + 1 + 1 + 1) % 2 = (i+1) % 2 by omega,
      show (i + 1 + 1 + 1) / 2 = (i+1) / 2 + 1 by omega] <;>
    simp [pow_succ]

theorem rot_cons (j : ℤ) (k : ℤ × ℤ) (E : ILS) :
    ILS.charTwistCM (k :: E) j = k :: rot j E := by
  simp [ILS.charTwistCM,List.mapIdx_cons,rot,ILS.charTwistCMRow]

@[simp] theorem rot_zero (E : ILS) : rot 0 E = E := by
  have h := ILS.charTwistCM_even ((0,0) :: E) 0 rfl
  rw [rot_cons] at h
  exact (List.cons.inj h).2

theorem rot_add (E : ILS) (j k : ℤ) : rot (j+k) E = rot k (rot j E) := by
  have h := ILS.charTwistCM_add ((0,0) :: E) j k
  simp only [rot_cons,List.cons.injEq,true_and] at h
  exact h

theorem rot_sign (E : ILS) (a : Bool) (j : ℤ) :
    sign a (rot j E) = rot j (sign a E) := by
  cases a <;> simp only [sign,Bool.false_eq_true,↓reduceIte,rot,ILS.twistBD,List.mapIdx_mapIdx] <;>
    congr 1 <;> funext i z <;>
    simp only [Function.comp_apply,ILS.charTwistCMRow,ILS.twistBDRow] <;>
    split_ifs <;> simp

theorem near_shift (u v : ℤ × ℤ) (E : ILS) :
    near (u :: v :: E) = (-u.1,-u.2) :: v :: far E := by
  simp [near,rot,far,List.mapIdx_cons,ILS.charTwistCMRow]

theorem far_shift (u v : ℤ × ℤ) (E : ILS) :
    far (u :: v :: E) = u :: v :: near E := by
  simp [near,rot,far,List.mapIdx_cons,ILS.charTwistCMRow]
  congr 1
  funext i z
  split_ifs <;> first | rfl | omega

theorem signs_near (E : ILS) : sign true (near E) = sign false (far E) := by
  simp only [near,rot,far,sign,Bool.false_eq_true,↓reduceIte,ILS.twistBD,List.mapIdx_mapIdx]
  congr 1
  funext i z
  simp only [Function.comp_apply,ILS.twistBDRow,ILS.charTwistCMRow]
  split_ifs <;> first | rfl | omega | simp [pow_succ]

theorem signs_far (E : ILS) : sign true (far E) = sign false (near E) := by
  have h := congrArg (sign true) (congrArg (sign false) (signs_near E))
  rw [sign_comm,sign_twice,sign_twice] at h
  exact h.symm

theorem sign_far_comm (E : ILS) : sign true (far E) = far (sign true E) := by
  rw [← sign_twice false (far (sign true E)),← signs_near,near,← rot_sign,sign_twice,signs_far]

/-- Two zero marks inserted by a balanced pair at the minimum weight. -/
def pad (E : ILS) : ILS := (0,0) :: (0,0) :: E

/-- Relative signs between the two truncated suffixes, in cyclic order. -/
inductive Phase where
  | near | first | far | second

def Phase.act : Phase → ILS → ILS
  | .near => RepeatedSuffix.near
  | .first => fun E ↦ sign false (RepeatedSuffix.far E)
  | .far => RepeatedSuffix.far
  | .second => fun E ↦ sign false (RepeatedSuffix.near E)

def Phase.next : Phase → Phase
  | .near => .first
  | .first => .far
  | .far => .second
  | .second => .near

/-- Restoring two equal rows rotates the required relation by one step. -/
theorem Phase.step (f : Phase) (E : ILS) :
    sign true (pad (f.next.act E)) = f.act (pad E) := by
  cases f <;> simp [act,next,pad,shift,near_shift,far_shift,signs_near,signs_far]

theorem Phase.first_fixed {E : ILS} (h : sign true E = E) : Phase.first.act E = RepeatedSuffix.near E := by
  simp only [act]
  rw [← signs_near,RepeatedSuffix.near,rot_sign,h]

theorem Phase.second_fixed {E : ILS} (h : sign true E = E) : Phase.second.act E = RepeatedSuffix.far E := by
  simp only [act]
  rw [← signs_far,sign_far_comm,h]

end DualPart.RepeatedSuffix
