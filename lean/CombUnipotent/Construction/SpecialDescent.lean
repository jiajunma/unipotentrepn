import CombUnipotent.MYD.LegacyOrthogonalOutput
import CombUnipotent.MYD.EndpointShapeTail
import CombUnipotent.MYD.BDInverse

/-!
# The special shapes in JAMS (3.7), independently of all primitive selections

All the classification statements below quantify over the paintings of
one fixed pair of shapes. The historical D test in drclift.py counts c's
in the entire first column and s's only in a suffix. The two counts express
exactly the interval test of JEMS §10.4(a). On the JAMS shapes the second
branch of JEMS is absent. Removing the suffix test is a different change.
-/

namespace BMSZ.Construction.SpecialDescent
open DualPart
open BMSZ.Counting.LegacyFill BMSZ.Counting.LegacyTwist

variable {dp : DualPart} {τ : PBP}

/-- No choice variable occurs in this domain. -/
abbrev Domain (dp : DualPart) := Paintings dp .D ∅

theorem on_shape (t : Domain dp) : t.val ∈ atSelection dp .D ∅ :=
  (mem_atSelection _ _ _ _).mpr t.property

theorem only_special (t : Domain dp) : Special dp t.val := by
  rw [Special,t.property.1]
  exact on_shape t

theorem empty_extension (t : Domain dp) : (t.val,∅) ∈ extended dp .D :=
  (mem_extended _ _ _ _).mpr ⟨by simp [PPSet.IsPrimitiveFor,PPSet.HasPair],t.property⟩

theorem no_swap (t : Domain dp) : ¬ t.val.has23_D := by
  obtain ⟨_,he,hf⟩ := DualPart.Counting.D_heights (on_shape t) (by simp)
  have := row_le dp (show 2 ≤ 3 by decide)
  unfold PBP.has23_D
  omega

/-- The equality in the corner test is a row equality on these shapes. -/
theorem balanced (hg : GoodParity dp .D) (t : Domain dp) :
    t.val.P.shape.colLen 1 = t.val.Q.shape.colLen 0 + 1 ↔
      row dp 2 = row dp 3 ∧ 0 < row dp 3 := by
  obtain ⟨_,he,hf⟩ := DualPart.Counting.D_heights (on_shape t) (by simp)
  have h := row_le dp (show 2 ≤ 3 by decide)
  by_cases hp : 0 < row dp 3
  · have := hg.mod_row hp
    have := hg.mod_row (hp.trans_le h)
    omega
  · omega

theorem count_drop (P : PaintedYoungDiagram) (k : ℕ) (x : DRCSymbol) :
    ((column P 0).drop k).count x = 0 ↔
      ∀ i < P.shape.colLen 0, k ≤ i → P.paint i 0 ≠ x := by
  rw [List.count_eq_zero]
  constructor
  · intro hn i hi hk he
    apply hn
    refine List.mem_iff_getElem.mpr ⟨i-k,by rw [List.length_drop,column_length]; omega,?_⟩
    rw [List.getElem_drop,column_get,Nat.add_sub_of_le hk,he]
  · intro h hm
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hm
    rw [List.length_drop,column_length] at hj
    rw [List.getElem_drop,column_get] at he
    exact h (k+j) (by omega) (by omega) he

/-- The predicate in combunipotent/drclift.py, lines 187–192.
The equality of the lengths ensures the second column is nonempty. -/
def drclift (τ : PBP) : Prop :=
  let a := column τ.P 0
  let b := column τ.P 1
  let y := column τ.Q 0
  b.length = y.length + 1 ∧ a.count .c = 0 ∧
    (a.drop (b.length - 1)).count .s = 0 ∧ b.getD (b.length - 1) .dot = .c

theorem drclift_iff (hd : τ.γ = .D) : drclift τ ↔ τ.correctD := by
  rw [PBP.correctD_interval]
  simp only [drclift,column_length]
  by_cases hm : τ.P.shape.colLen 1 = τ.Q.shape.colLen 0 + 1
  · have hz := count_drop τ.P 0 .c
    rw [List.drop_zero] at hz
    rw [hm,Nat.add_sub_cancel,hz,count_drop,column_getD (by omega)]
    constructor
    · rintro ⟨_,hn,hs,hc⟩
      refine ⟨rfl,hc,?_⟩
      intro i hi hl
      have h₁ := hn i hi (Nat.zero_le _)
      have h₂ := hs i hi hl
      have h₃ := τ.col0_nonDot_tail_D hd hl hi
      revert h₁ h₂ h₃
      cases τ.P.paint i 0 <;> decide
    · rintro ⟨_,hc,ha⟩
      refine ⟨rfl,?_,?_,hc⟩
      · intro i hi _
        by_cases hl : i < τ.Q.shape.colLen 0
        · rw [τ.col0_dot_below_Q_D hd hl]; decide
        rcases ha i hi (le_of_not_gt hl) with he|he <;> rw [he] <;> decide
      · intro i hi hl
        rcases ha i hi hl with he|he <;> rw [he] <;> decide
  · simp [hm]

/-- Count and suffix tests in the two source programs on the same special shape. -/
theorem historical (t : Domain dp) :
    drclift t.val ↔ t.val.P.shape.colLen 1 = t.val.Q.shape.colLen 0 + 1 ∧
      t.val.P.paint (t.val.P.shape.colLen 1 - 1) 1 = .c ∧
      ∀ i < t.val.P.shape.colLen 0, t.val.P.shape.colLen 1 - 1 ≤ i →
        t.val.P.paint i 0 = .r ∨ t.val.P.paint i 0 = .d := by
  rw [drclift_iff t.property.1,PBP.correctD_interval]
  exact and_congr_right fun h ↦ by rw [h,Nat.add_sub_cancel]

theorem programs_agree (t : Domain dp) :
    ¬t.val.has23_D ∧
    (drclift t.val ↔ t.val.correctD) ∧ LegacyAC.descend t.val = some t.val.descended :=
  ⟨no_swap t,drclift_iff t.property.1,LegacyAC.descend_eq (empty_extension t)⟩

/-- The comparison is on a fixed special shape with no extra marking. -/
theorem endpoint_diff (t : Domain dp) :
    (t.val.endpointD ∧ ¬drclift t.val) ↔ t.val.endpointD ∧ .c ∈ t.val.excessD := by
  rw [drclift_iff t.property.1,PBP.correctD_iff]
  tauto

theorem obstruction (hg : GoodParity dp .D) :
    (∃ t : Domain dp, t.val.endpointD ∧ ¬drclift t.val) ↔
      row dp 2 = row dp 3 ∧ 0 < row dp 3 ∧ row dp 2 + 4 ≤ row dp 1 := by
  have hw : PPSet.IsPrimitiveFor ∅ .D (row dp) := by simp [PPSet.IsPrimitiveFor,PPSet.HasPair]
  rw [← endpoint_excess_iff_rows hg hw]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨_,empty_extension t,(endpoint_diff t).mp ht⟩
  · rintro ⟨τ,ht,he,hc⟩
    let t : Domain dp := ⟨τ,((mem_extended _ _ _ _).mp ht).2⟩
    exact ⟨t,(endpoint_diff t).mpr ⟨he,hc⟩⟩

/-- Both witnesses are in (3.7), with the same signature and zero epsilon.
They have different outputs under the interval rule. -/
theorem collision (hg : GoodParity dp .D) (he : row dp 2 = row dp 3)
    (hp : 0 < row dp 3) (hr : row dp 2 + 4 ≤ row dp 1) :
    ∃ t u : Domain dp, t ≠ u ∧ t.val.signature = u.val.signature ∧
      t.val.epsilon = 0 ∧ u.val.epsilon = 0 ∧
      t.val.EndpointDescent u.val.descended ∧ u.val.EndpointDescent u.val.descended ∧
      t.val.descended ≠ u.val.descended ∧ t.val.endpointTail.count .c = 2 := by
  obtain ⟨t,ht⟩ := (obstruction hg).mpr ⟨he,hp,hr⟩
  obtain ⟨ha,hc⟩ := (endpoint_diff t).mp ht
  obtain ⟨σ,hd,hl,hq,hn,hz,hε,_,h₁,h₂,h₃⟩ :=
    PBP.endpointD_collision_of_excess t.property.1 ha hc
  let u : Domain dp := ⟨σ,hd,hl.trans t.property.2.1,
    (congrArg PaintedYoungDiagram.shape hq).trans t.property.2.2⟩
  have hf := PBP.endpoint_epsilon_zero ha hc
  exact ⟨t,u,fun eq ↦ hn (congrArg Subtype.val eq),hz.symm,hf,hε.trans hf,h₁,h₂,h₃,
    PBP.endpointTail_two_c ha hc⟩

theorem recover (t u : Domain dp) (hz : t.val.signature = u.val.signature)
    (he : t.val.epsilon = u.val.epsilon) (hv : t.val.descended = u.val.descended) : t = u := by
  apply Subtype.ext
  apply prop_3_15_b (only_special t) (only_special u) (Or.inr t.property.1)
    (by rw [t.property.1,u.property.1]) t.val.isDescent_descended
  · rw [hv]
    exact u.val.isDescent_descended
  · exact hz
  · exact he

end BMSZ.Construction.SpecialDescent
