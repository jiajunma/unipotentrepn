import CombUnipotent.MYD

/-!
# Relabeling the published and corrected theta lifts

Section 3.1 of the sign corrections gives an involution on the markings
of each type. It intertwines the published lift with the corrected one.
Row lengths start at one, whereas the index used by `List.mapIdx` starts at zero.
-/

namespace ILS

/-- The rows on which the auxiliary involution changes both marks. -/
def relabelAt (γ : RootType) (ℓ : ℕ) : Bool :=
  match γ with
  | .M => decide (ℓ % 8 = 2 ∨ ℓ % 8 = 4)
  | .Bplus | .Bminus => decide (ℓ % 8 = 3 ∨ ℓ % 8 = 5)
  | .C | .D => false

def relabelRow (γ : RootType) (i : ℕ) (pq : ℤ × ℤ) : ℤ × ℤ :=
  if relabelAt γ (i + 1) then (-pq.1, -pq.2) else pq

/-- The involution R on B and M diagrams, extended by the identity on C and D. -/
def relabel (E : ILS) (γ : RootType) : ILS :=
  E.mapIdx (relabelRow γ)

theorem relabel_involutive (E : ILS) (γ : RootType) : (E.relabel γ).relabel γ = E := by
  apply List.ext_getElem
  · simp [relabel]
  · intro i hi hi'
    simp only [relabel, List.getElem_mapIdx, relabelRow]
    split <;> simp

theorem relabel_CD (E : ILS) (γ : RootType) (hγ : γ = .C ∨ γ = .D) :
    E.relabel γ = E := by
  apply List.ext_getElem
  · simp [relabel]
  · intro i hi hi'
    rcases hγ with rfl | rfl <;> simp [relabel, relabelRow, relabelAt]

private theorem relabelRow_zero (γ : RootType) (pq : ℤ × ℤ) :
    relabelRow γ 0 pq = pq := by
  cases γ <;> rfl

/-- R preserves the underlying signed Young diagram, row by row. -/
theorem relabel_natAbs (E : ILS) (γ : RootType) (i : ℕ) (hi : i < E.length) :
    let hi' : i < (E.relabel γ).length := by simpa [relabel] using hi
    ((E.relabel γ)[i].1.natAbs, (E.relabel γ)[i].2.natAbs) =
      (E[i].1.natAbs, E[i].2.natAbs) := by
  simp only [relabel, List.getElem_mapIdx, relabelRow]
  split <;> simp

private theorem relabel_zipIdx (E : ILS) (γ : RootType) :
    (E.relabel γ).zipIdx = E.zipIdx.map fun ⟨pq, i⟩ ↦ (relabelRow γ i pq, i) := by
  apply List.ext_getElem
  · simp [relabel]
  · intro i hi hi'
    simp [relabel, List.getElem_zipIdx]

theorem relabel_sign (E : ILS) (γ : RootType) : sign (E.relabel γ) = sign E := by
  simp only [sign, relabel_zipIdx, List.foldl_map]
  congr 1
  funext acc x
  rcases x with ⟨pq, i⟩
  simp only [relabelRow]
  split <;> simp [signRow]

theorem relabel_firstColSign (E : ILS) (γ : RootType) :
    firstColSign (E.relabel γ) = firstColSign E := by
  simp only [firstColSign, relabel_zipIdx, List.foldl_map]
  congr 1
  funext acc x
  rcases x with ⟨pq, i⟩
  simp only [relabelRow]
  split <;> simp [firstColSignRow]

theorem relabel_contains (E : ILS) (γ : RootType) (pq : ℤ × ℤ) :
    (E.relabel γ).contains pq ↔ E.contains pq := by
  cases E <;> simp [relabel, List.mapIdx_cons, relabelRow_zero, contains]

theorem relabel_truncate (E : ILS) (γ : RootType) (pq : ℤ × ℤ) :
    (E.truncate pq).relabel γ = (E.relabel γ).truncate pq := by
  cases E <;> simp [relabel, List.mapIdx_cons, relabelRow_zero, truncate]

/-- R commutes with the sign twist used before and after AC lifts. -/
theorem relabel_twistBD (E : ILS) (γ : RootType) (tp tn : ℤ) :
    (E.twistBD tp tn).relabel γ = (E.relabel γ).twistBD tp tn := by
  simp only [relabel, twistBD, List.mapIdx_mapIdx]
  congr 1
  funext i pq
  simp only [Function.comp_apply, relabelRow, twistBDRow]
  split_ifs <;> simp

/-- R commutes with every power of the determinant character T. -/
theorem relabel_charTwistCM (E : ILS) (γ : RootType) (j : ℤ) :
    (E.charTwistCM j).relabel γ = (E.relabel γ).charTwistCM j := by
  simp only [relabel, charTwistCM, List.mapIdx_mapIdx]
  congr 1
  funext i pq
  simp only [Function.comp_apply, relabelRow, charTwistCMRow]
  split_ifs <;> rfl

/-- In the M → B direction the changed row lengths shift from 2,4 to 3,5 modulo 8. -/
theorem relabelB_cons (E : ILS) (pq : ℤ × ℤ) :
    relabel (pq :: E) .Bplus = pq :: E.relabel .M := by
  simp only [relabel, List.mapIdx_cons, relabelRow_zero]
  congr 2
  funext i x
  have h : ((i + 1 + 1) % 8 = 3 ∨ (i + 1 + 1) % 8 = 5) ↔
      ((i + 1) % 8 = 2 ∨ (i + 1) % 8 = 4) := by omega
  simp [relabelRow, relabelAt, h]

/-- In the B → M direction shifting 3,5 to 4,6 and twisting at 2,6 leaves 2,4. -/
theorem relabelM_cons (E : ILS) (pq : ℤ × ℤ) :
    relabel (pq :: E) .M = charTwistCM (pq :: E.relabel .Bplus) 1 := by
  simp only [relabel, charTwistCM, List.mapIdx_cons, relabelRow_zero,
    List.mapIdx_mapIdx]
  congr 2
  funext i x
  simp [Function.comp, relabelRow, relabelAt, charTwistCMRow]
  split_ifs <;> first | rfl | omega | simp

/-- Relabeling commutes with the augmentation and split rules up to a single T.
    In the split case the first source row is unchanged by R, so the two
    inequalities selecting terms and the decrements are preserved separately. -/
theorem thetaLiftToCMTerms_relabelB (E : ILS) (n : ℤ) :
    thetaLiftToCMTerms (E.relabel .Bplus) n =
      (thetaLiftToCMTerms E n).map (fun F ↦ (F.relabel .M).charTwistCM 1) := by
  simp only [thetaLiftToCMTerms, relabel_sign, relabel_firstColSign]
  split
  · simp [augment, relabelM_cons, charTwistCM_involutive]
  split
  · cases E with
    | nil => rfl
    | cons pq E =>
      simp only [relabelB_cons, List.map_append, apply_ite (List.map _), List.map_nil,
        List.map_cons, augment, relabelM_cons, charTwistCM_involutive]
  · rfl

/-- The published lift is used solely to state the comparison theorem.
    The two formulas differ only for target M. -/
def thetaLiftPublished (E : ILS) (γ : RootType) (p q : ℤ) : List ILS :=
  match γ with
  | .M => (thetaLiftToCMTerms E p).map fun F ↦
      F.charTwistCM (((sign E).1 - (sign E).2 - 1) / 2)
  | _ => thetaLift E γ p q

/-- The corrected B → M lift after R_B equals R_M after the published lift. -/
theorem thetaLift_BM_relabelB (E : ILS) (n : ℤ) :
    thetaLift_BM (E.relabel .Bplus) n =
      (thetaLiftPublished E .M n n).map (fun F ↦ F.relabel .M) := by
  rw [thetaLift_BM_eq_twist_published, relabel_sign, thetaLiftToCMTerms_relabelB]
  simp only [thetaLiftPublished, List.map_map, Function.comp_def, relabel_charTwistCM]
  congr 1
  funext F
  rw [← charTwistCM_add, ← charTwistCM_add]
  apply charTwistCM_parity
  omega

/-- The M → B formula is unchanged and intertwines R_M and R_B. -/
theorem thetaLift_MB_relabelM (E : ILS) (p q : ℤ) :
    thetaLift_MB (E.relabel .M) p q = (thetaLift_MB E p q).map (fun F ↦ F.relabel .Bplus) := by
  simp only [thetaLift_MB, relabel_sign, relabel_firstColSign]
  split <;> simp [augment, relabelB_cons, relabel_charTwistCM]

/-- Conjugacy for every target type. B⁺ and B⁻ have the same R_B. -/
theorem thetaLift_relabel (E : ILS) (γ : RootType) (p q : ℤ) :
    thetaLift (E.relabel γ.dualDescent) γ p q =
      (thetaLiftPublished E γ p q).map (fun F ↦ F.relabel γ) := by
  cases γ with
  | Bplus | Bminus => exact thetaLift_MB_relabelM E p q
  | M => exact thetaLift_BM_relabelB E p
  | C | D =>
    simp [RootType.dualDescent, thetaLiftPublished, relabel_CD]

end ILS

namespace ACResult

/-- Apply R termwise, preserving the order of terms and every coefficient. -/
def relabel (ac : ACResult) (γ : RootType) : ACResult :=
  ac.map fun ⟨c, E⟩ ↦ (c, E.relabel γ)

theorem relabel_involutive (ac : ACResult) (γ : RootType) : (ac.relabel γ).relabel γ = ac := by
  simp [relabel, List.map_map, Function.comp_def, ILS.relabel_involutive]

theorem relabel_nonzero (ac : ACResult) (γ : RootType) :
    (ac.relabel γ).Nonzero ↔ ac.Nonzero := by
  simp [relabel, Nonzero]

theorem relabel_multiplicityFree (ac : ACResult) (γ : RootType) :
    (ac.relabel γ).MultiplicityFree ↔ ac.MultiplicityFree := by
  have hinj : Function.Injective (fun E : ILS ↦ E.relabel γ) :=
    Function.Involutive.injective (fun E ↦ ILS.relabel_involutive E γ)
  have heq (E F : ILS) : E.relabel γ = F.relabel γ ↔ E = F := hinj.eq_iff
  simp only [multiplicityFree_iff_pairwise, relabel, List.pairwise_map, ne_eq, heq]

theorem relabel_twistBD (ac : ACResult) (γ : RootType) (tp tn : ℤ) :
    (ac.twistBD tp tn).relabel γ = (ac.relabel γ).twistBD tp tn := by
  simp [relabel, twistBD, List.map_map, Function.comp_def, ILS.relabel_twistBD]

/-- Linear extension of the published comparison formula. -/
def thetaLiftPublished (ac : ACResult) (γ : RootType) (p q : ℤ) : ACResult :=
  ac.flatMap fun ⟨c, E⟩ ↦ (E.thetaLiftPublished γ p q).map fun F ↦ (c, F)

theorem thetaLift_relabel (ac : ACResult) (γ : RootType) (p q : ℤ) :
    (ac.relabel γ.dualDescent).thetaLift γ p q =
      (ac.thetaLiftPublished γ p q).relabel γ := by
  simp [relabel, thetaLift, thetaLiftPublished, List.flatMap_map, List.map_flatMap,
    ILS.thetaLift_relabel, List.map_map, Function.comp_def]

end ACResult

namespace AC

/-- The recursion (11.2) with the published theta lift. -/
def stepPublished (source : ACResult) (γ : RootType) (p q : ℤ) (ε_τ ε_wp : Fin 2) : ACResult :=
  let twisted := if (γ = .C ∨ γ = .M) ∧ ε_wp = 1 then source.twistBD (-1) (-1) else source
  let lifted := twisted.thetaLiftPublished γ p q
  if (γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) ∧ ε_τ = 1 then lifted.twistBD 1 (-1) else lifted

/-- Relabeling the input commutes with both twists in the AC recursion. -/
theorem step_relabel (source : ACResult) (γ : RootType) (p q : ℤ) (ε_τ ε_wp : Fin 2) :
    step (source.relabel γ.dualDescent) γ p q ε_τ ε_wp =
      (stepPublished source γ p q ε_τ ε_wp).relabel γ := by
  simp only [step, stepPublished, ite_and]
  split_ifs <;> simp only [← ACResult.relabel_twistBD, ACResult.thetaLift_relabel]

/-- The initial diagrams have row lengths at most one. -/
theorem base_relabel (γ : RootType) : (base γ).relabel γ = base γ := by
  cases γ <;> rfl

/-- An inner-first chain of compatible types. Descent from M allows both B signs. -/
inductive IsLiftChain : RootType → List ACStepData → RootType → Prop
  | nil (γ : RootType) : IsLiftChain γ [] γ
  | cons {γ δ : RootType} {d : ACStepData} {ds : List ACStepData}
      (h : γ = d.γ.dualDescent ∨ γ = .Bminus ∧ d.γ = .M)
      (rest : IsLiftChain d.γ ds δ) : IsLiftChain γ (d :: ds) δ

/-- The combinatorial cycle obtained by iterating the published formula. -/
def foldPublished (γ : RootType) (ds : List ACStepData) : ACResult :=
  ds.foldl (fun ac d ↦ stepPublished ac d.γ d.p d.q d.ε_τ d.ε_wp) (base γ)

private theorem foldl_relabel {γ δ : RootType} {ds : List ACStepData}
    (h : IsLiftChain γ ds δ) (source : ACResult) :
    ds.foldl (fun ac d ↦ step ac d.γ d.p d.q d.ε_τ d.ε_wp) (source.relabel γ) =
      (ds.foldl (fun ac d ↦ stepPublished ac d.γ d.p d.q d.ε_τ d.ε_wp) source).relabel δ := by
  induction h generalizing source with
  | nil => rfl
  | @cons γ δ d ds hs _ ih =>
    have hR : source.relabel γ = source.relabel d.γ.dualDescent := by
      rcases hs with rfl | ⟨rfl, hm⟩
      · rfl
      · rw [hm]
        rfl
    rw [List.foldl_cons, List.foldl_cons, hR, step_relabel]
    exact ih _

/-- The corrected cycle is R applied to the published cycle, including split lifts. -/
theorem fold_relabel {γ δ : RootType} {ds : List ACStepData} (h : IsLiftChain γ ds δ) :
    fold γ ds = (foldPublished γ ds).relabel δ := by
  simpa only [fold, foldPublished, base_relabel] using foldl_relabel h (base γ)

end AC
