import CombUnipotent.MYD.TypedThetaPaper

/-! # When the ordinary paper lifts specialize to the executable recursion

The orthogonal target uses defect zero. For a balanced target the
augmentation parameter calculated from the input determines the standard,
split or zero case. These identities hold in the integral marked group.
-/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open _root_.ILS _root_.ACResult BMSZ.Analysis
variable {γ : RootType} {s : Kind} {L : ACResult} {E : ILS} {u : ℤ × ℤ} {n k : ℤ}

theorem truncate_zero : linearTruncate (0,0) = LinearMap.id := by
  apply ext_on_generators
  intro E
  rw [truncate_generator,LinearMap.id_apply]
  have hc : E.contains (0,0) := by
    cases E with
    | nil => rfl
    | cons _ _ => simp only [ILS.contains]; omega
  rw [ite_eq_left hc]
  cases E <;> simp [ILS.truncate]

theorem split_zero : split 0 = LinearMap.id := by
  simp [split,truncate_zero]

theorem split_one : split 1 = linearTruncate (1,0) + linearTruncate (0,1) := by
  simp [split,Finset.sum_range_succ,add_comm]

private theorem marked_double {a b : ℤ} (h : Augment.Legal s (2*a,2*b)) :
    Augment.marked s (2*a,2*b) = linearAugment (a,b) := by
  have hh := h.1
  have he : SYD.intPair (Augment.half (2*a,2*b)) = (a,b) := by
    simp only [Augment.double,SYD.intPair,Prod.mk.injEq] at hh ⊢
    omega
  rw [Augment.marked,ite_eq_left h,he]

private theorem marked_bd (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (a b : ℤ) (X : ILS) :
    Augment.marked (ordinary γ) (2*a,2*b) (generator X) =
      if 0 ≤ a ∧ 0 ≤ b then generator ((a,b) :: X) else 0 := by
  have hh : Augment.Legal (ordinary γ) (2*a,2*b) ↔ 0 ≤ a ∧ 0 ≤ b := by
    rw [Augment.legal_coordinates]
    rcases ho with rfl|rfl|rfl <;> simp [ordinary,RowOK,oddFree,quaternionic]
  split
  · next he => rw [marked_double (hh.mpr he),Augment.linearAugment_generator]
  · next he => rw [(Augment.invalid (mt hh.mp he)).1,LinearMap.zero_apply]

/-- In (9.31) defect zero gives the exact implemented operator, including
the zero output when an added multiplicity would be negative. -/
theorem bd_zero (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) (p q : ℤ) :
    bd γ p q 0 = linearTheta γ p q := by
  apply ext_on_generators
  intro X
  rw [bd_generator,bdTerm,Nat.cast_zero,truncate_zero,LinearMap.id_apply,T_generator,linearTheta_generator]
  simp only [bdWeight,Nat.cast_zero,add_zero,marked_bd ho]
  rcases ho with rfl|rfl|rfl <;>
    simp only [ILS.thetaLift,thetaLift_CD,thetaLift_MB,bdExponent,ge_iff_le] <;>
    split_ifs <;> simp_all [realize,generator,ILS.augment]

private theorem marked_cm (hm : γ = .C ∨ γ = .M) (hk : 0 ≤ k) :
    Augment.marked (ordinary γ) (2*k,2*k) = linearAugment (k,k) := by
  apply marked_double
  rw [Augment.legal_coordinates]
  rcases hm with rfl|rfl <;> simp [ordinary,RowOK,oddFree,Augment.half] <;> omega

private theorem cmAugment_realize (L : ACResult) (j k : ℤ) :
    (L.cmAugment j k).realize = linearT j (linearAugment (k,k) L.realize) := by
  rw [← realize_augment,← realize_T]
  simp only [cmAugment,ACResult.augment,ACResult.charTwistCM,List.map_map,Function.comp_def]

private theorem cm_step (_hm : γ = .C ∨ γ = .M) (L : ACResult) (n : ℤ) :
    (AC.step L γ n n 0 0).realize = linearTheta γ n n L.realize := by
  rw [AC.realize_step]
  simp [AC.linearStep]

/-- Whole-cycle comparison in the standard case, with defect zero. -/
theorem cm_standard (hm : γ = .C ∨ γ = .M) (hd : L.CMData u n k) (hk : 0 ≤ k) :
    linearTheta γ n n L.realize = cm γ (γ.cmExponent u) 0 (2*k) L.realize := by
  rw [← cm_step hm,cm_standard_cycle hm hd hk,pre_zero,cmAugment_realize,cm,
    split_zero,marked_cm hm hk]
  rfl

/-- Whole-cycle comparison at defect one and diagonal multiplicity zero.
Both survival tests are taken before augmentation. -/
theorem cm_split (hm : γ = .C ∨ γ = .M) (hd : L.CMData u n (-1)) :
    linearTheta γ n n L.realize = cm γ (γ.cmExponent u) 1 0 L.realize := by
  have hh : Augment.marked (ordinary γ) (0,0) = linearAugment (0,0) := by
    simpa using marked_cm hm (le_refl (0 : ℤ))
  have hp : L.truncPlus.realize = linearTruncate (1,0) L.realize := realize_cut L true
  have hq : L.truncMinus.realize = linearTruncate (0,1) L.realize := realize_cut L false
  rw [← cm_step hm,realize_perm (cm_split_cycle hm hd _),realize_append,cmAugment_realize,
    cmAugment_realize,hp,hq,cm,split_one,hh,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.add_apply,map_add,map_add]

/-- The source-dependent specialization, before choosing the character convention. -/
def cmCase (γ : RootType) (E : ILS) (n j : ℤ) : MarkedCycle :=
  let a := n-E.sign.1-E.firstColSign.2
  if 0 ≤ a then cm γ j 0 (2*a) (generator E)
  else if a = -1 then cm γ j 1 0 (generator E)
  else 0

theorem cm_cases (hm : γ = .C ∨ γ = .M) (hE : Typed (ordinary γ).dual E) (n : ℤ) :
    linearTheta γ n n (generator E) = cmCase γ E n (γ.cmExponent E.sign) := by
  have ho : E.IsOrthogonal := by
    rw [← ordinary_dual,typed_iff_validFor] at hE
    rcases hm with rfl|rfl <;> exact hE
  let a := n-E.sign.1-E.firstColSign.2
  have hd : CMData [(1,E)] E.sign n a := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨rfl,rfl,(ho.augmentation_eq n).symm⟩
  have he : generator E = realize [(1,E)] := by simp [generator,realize]
  change _ = if 0 ≤ a then _ else if a = -1 then _ else _
  split
  · next hk => rw [he]; exact cm_standard hm hd hk
  · next hk =>
    split
    · next hh => rw [he]; rw [hh] at hd; exact cm_split hm hd
    · next hh =>
      have hs := ho.thetaLiftToCMTerms_nil n (show a < -1 by omega)
      rw [linearTheta_generator]
      rcases hm with rfl|rfl <;> simp [ILS.thetaLift,thetaLift_DC,thetaLift_BM,hs]

/-- Using the printed exponent in (9.32) gives exactly the published list
in the same specializations. The M input signature is read before splitting. -/
theorem published_M (hE : Typed (ordinary .M).dual E) (n : ℤ) :
    realize ((E.thetaLiftPublished .M n n).map (Prod.mk 1)) =
      cmCase .M E n ((E.sign.1-E.sign.2-1)/2) := by
  have ht : Function.Injective (linearT 1) := by
    intro a b he
    have hi : ∀ X, linearT 1 (linearT 1 X) = X := fun X ↦
      LinearMap.congr_fun (linearT_squared 1) X
    exact (hi a).symm.trans ((congrArg (linearT 1) he).trans (hi b))
  apply ht
  have he : linearT 1 (realize ((E.thetaLiftPublished .M n n).map (Prod.mk 1))) =
      linearTheta .M n n (generator E) := by
    rw [← realize_T,linearTheta_generator,ILS.thetaLift,thetaLift_BM_eq_twist_published]
    simp only [ACResult.charTwistCM,ILS.thetaLiftPublished,List.map_map,Function.comp_def]
  rw [he,cm_cases (γ := .M) (.inr rfl) hE]
  simp only [cmCase,RootType.cmExponent,↓reduceIte]
  split
  · rw [corrected_M,LinearMap.comp_apply]
  · split
    · rw [corrected_M,LinearMap.comp_apply]
    · rw [map_zero]

end BMSZ.Orbit.MYD.Theta
