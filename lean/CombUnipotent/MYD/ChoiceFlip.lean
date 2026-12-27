import CombUnipotent.MYD.StandaloneLift
import CombUnipotent.MYD.DescentSignature

/-!
# How one primitive choice changes the marks

Row indices here are zero based. Starting at index k, negate both
coordinates at every second index. At k = 0 this is the determinant
twist. At positive k the operation passes through both branches of
a lift, including either truncation.
-/

namespace ILS

def flipRow (k i : ℕ) (x : ℤ × ℤ) : ℤ × ℤ :=
  if k ≤ i ∧ (i - k) % 2 = 0 then (-x.1,-x.2) else x

def flipFrom (E : ILS) (k : ℕ) : ILS := E.mapIdx (flipRow k)

theorem flipFrom_cons (x : ℤ × ℤ) (E : ILS) (k : ℕ) :
    flipFrom (x :: E) (k+1) = x :: E.flipFrom k := by
  simp [flipFrom,List.mapIdx_cons,flipRow]
  apply congrArg (fun f ↦ E.mapIdx f)
  funext i z
  simp [flipRow]

theorem flipFrom_zero (E : ILS) : E.flipFrom 0 = E.twistBD (-1) (-1) := by
  apply congrArg (fun f ↦ E.mapIdx f)
  funext i z
  simp only [flipRow,twistBDRow,Nat.zero_le,true_and,Nat.sub_zero]
  split_ifs with h g
  · omega
  · simp [pow_succ,← mul_pow]
  · rfl
  · omega

theorem flipFrom_markedRows (E : ILS) (k i : ℕ) :
    (E.flipFrom k).markedRows i = flipRow k i (E.markedRows i) := by
  simp only [markedRows,flipFrom,List.getD,List.getElem?_mapIdx]
  cases E[i]? with
  | none => simp [flipRow]
  | some z => rfl

theorem flipFrom_unmark (E : ILS) (k : ℕ) : (E.flipFrom k).unmark = E.unmark := by
  apply List.ext_getElem
  · simp [unmark,flipFrom]
  intro i hi hj
  simp only [unmark,flipFrom,List.getElem_map,List.getElem_mapIdx,flipRow]
  split <;> simp

theorem flipFrom_twist (E : ILS) (k : ℕ) (p q : ℤ) :
    (E.flipFrom k).twistBD p q = (E.twistBD p q).flipFrom k := by
  simp only [flipFrom,twistBD,List.mapIdx_mapIdx]
  apply congrArg (fun f ↦ E.mapIdx f)
  funext i z
  simp only [Function.comp_apply,flipRow,twistBDRow]
  split_ifs <;> simp

theorem flipFrom_T (E : ILS) (k : ℕ) (j : ℤ) :
    (E.flipFrom k).charTwistCM j = (E.charTwistCM j).flipFrom k := by
  simp only [flipFrom,charTwistCM,List.mapIdx_mapIdx]
  apply congrArg (fun f ↦ E.mapIdx f)
  funext i z
  simp only [Function.comp_apply,flipRow,charTwistCMRow]
  split_ifs <;> rfl

private theorem flipFrom_zip (E : ILS) (k : ℕ) :
    (E.flipFrom k).zipIdx = E.zipIdx.map fun ⟨x,i⟩ ↦ (flipRow k i x,i) := by
  apply List.ext_getElem
  · simp [flipFrom]
  intro i hi hj
  simp [flipFrom,List.getElem_zipIdx]

theorem flipFrom_sign (E : ILS) (k : ℕ) : (E.flipFrom k).sign = E.sign := by
  simp only [sign,flipFrom_zip,List.foldl_map]
  congr 1
  funext acc x
  rcases x with ⟨z,i⟩
  simp only [flipRow]
  split <;> simp [signRow]

theorem flipFrom_first (E : ILS) (k : ℕ) :
    (E.flipFrom k).firstColSign = E.firstColSign := by
  simp only [firstColSign,flipFrom_zip,List.foldl_map]
  congr 1
  funext acc x
  rcases x with ⟨z,i⟩
  simp only [flipRow]
  split <;> simp [firstColSignRow]

theorem flipFrom_terms (E : ILS) (k : ℕ) (n : ℤ) :
    (E.flipFrom (k+1)).thetaLiftToCMTerms n =
      (E.thetaLiftToCMTerms n).map (fun F ↦ F.flipFrom (k+2)) := by
  simp only [thetaLiftToCMTerms,flipFrom_sign,flipFrom_first]
  split
  · simp [augment,flipFrom_cons]
  split
  · cases E with
    | nil => rfl
    | cons z E =>
      rw [flipFrom_cons]
      simp only [List.map_append]
      split_ifs <;> simp [augment,flipFrom_cons]
  · rfl

theorem flipFrom_lift (E : ILS) (k : ℕ) (γ : RootType) (p q : ℤ) :
    (E.flipFrom (k+1)).thetaLift γ p q =
      (E.thetaLift γ p q).map (fun F ↦ F.flipFrom (k+2)) := by
  cases γ <;>
    simp only [thetaLift,thetaLift_DC,thetaLift_BM,thetaLift_CD,thetaLift_MB,
      flipFrom_sign,flipFrom_first,flipFrom_terms,List.map_map,Function.comp_def,flipFrom_T]
  all_goals split <;> simp [augment,flipFrom_cons]

end ILS

namespace ACResult

def flipFrom (L : ACResult) (k : ℕ) : ACResult :=
  L.map fun t ↦ (t.1,t.2.flipFrom k)

theorem forgetMarks_flipFrom (L : ACResult) (k : ℕ) :
    (L.flipFrom k).forgetMarks = L.forgetMarks := by
  simp [flipFrom,forgetMarks,Function.comp_def,ILS.flipFrom_unmark]

theorem flipFrom_twist (L : ACResult) (k : ℕ) (p q : ℤ) :
    (L.flipFrom k).twistBD p q = (L.twistBD p q).flipFrom k := by
  simp [flipFrom,twistBD,Function.comp_def,ILS.flipFrom_twist]

theorem flipFrom_lift (L : ACResult) (k : ℕ) (γ : RootType) (p q : ℤ) :
    (L.flipFrom (k+1)).thetaLift γ p q = (L.thetaLift γ p q).flipFrom (k+2) := by
  simp [flipFrom,thetaLift,List.map_flatMap,List.flatMap_map,Function.comp_def,
    ILS.flipFrom_lift]

theorem flipFrom_step (L : ACResult) {k : ℕ} (hk : 0 < k)
    (γ : RootType) (p q : ℤ) (e f : Fin 2) :
    AC.step (L.flipFrom k) γ p q e f = (AC.step L γ p q e f).flipFrom (k+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [AC.step,ite_and]
  split_ifs <;> simp only [flipFrom_twist,flipFrom_lift,Nat.succ_eq_add_one]

theorem flipFrom_cm (L : ACResult) (j k : ℤ) :
    cmAugment (L.pre 1) j k = flipFrom (cmAugment (L.pre 0) j k) 1 := by
  simp [pre,cmAugment,flipFrom,Function.comp_def,ILS.innerPreTwist,
    ← ILS.flipFrom_T,ILS.augment,ILS.flipFrom_cons,ILS.flipFrom_zero]

end ACResult
