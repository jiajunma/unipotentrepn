import CombUnipotent.MYD.Validity
import CombUnipotent.MYD.Relabel

/-!
# Validity and signature through the associated-cycle recursion

An inner-first chain records the actual target type at each step. Either sign of B
is allowed next to M. At C and M targets both signature entries must coincide.
The row condition concerns the parity of row lengths. The parity of the total
dimension distinguishing B and D is a separate condition on the target signature.

The results apply to every surviving summand, including both split branches.
They do not assert nonvanishing of a lift.
-/

namespace ILS

/-- The C/M row condition. Equal nonnegative multiplicities occur at odd lengths. -/
def IsSymplectic (E : ILS) : Prop :=
  ∀ (i : ℕ) (hi : i < E.length), (i + 1) % 2 = 1 → E[i].1 = E[i].2 ∧ 0 ≤ E[i].1

/-- The marked row condition appropriate to a target type. -/
def ValidFor (E : ILS) : RootType → Prop
  | .C | .M => E.IsSymplectic
  | .Bplus | .Bminus | .D => E.IsOrthogonal

/-- The character twist on C/M changes only even-length rows. -/
theorem IsSymplectic.charTwistCM {E : ILS} (h : E.IsSymplectic) (j : ℤ) :
    (E.charTwistCM j).IsSymplectic := by
  intro i hi he
  have hn : ¬ (j % 2 = 1 ∧ (i + 1) % 4 = 2) := by omega
  simp only [ILS.charTwistCM, List.length_mapIdx] at hi
  simp only [ILS.charTwistCM, List.getElem_mapIdx, charTwistCMRow, if_neg hn]
  exact h i hi he

/-- Augmentation moves all old odd-length rows to even lengths. -/
theorem IsSymplectic.augment {E : ILS} (h : E.IsSymplectic) (pq : ℤ × ℤ) :
    (ILS.augment pq E).IsOrthogonal := by
  rintro (_ | i) hi he
  · omega
  · simp only [ILS.augment, List.length_cons, Nat.succ_lt_succ_iff] at hi
    exact h i hi (by omega)

/-- For C/M the new row must itself have equal nonnegative multiplicities. -/
theorem IsOrthogonal.augment {E : ILS} (h : E.IsOrthogonal) {p q : ℤ}
    (he : p = q) (hp : 0 ≤ p) : (ILS.augment (p, q) E).IsSymplectic := by
  rintro (_ | i) hi hi'
  · exact ⟨he, hp⟩
  · simp only [ILS.augment, List.length_cons, Nat.succ_lt_succ_iff] at hi
    exact h i hi (by omega)

/-- A split lift subtracts only from the row of length one, unconstrained on B/D. -/
theorem IsOrthogonal.replace_head {E : ILS} {pq : ℤ × ℤ}
    (h : IsOrthogonal (pq :: E)) (rs : ℤ × ℤ) : IsOrthogonal (rs :: E) := by
  rintro (_ | i) hi he
  · omega
  · exact h (i + 1) hi he

/-- Standard and split terms of the lift to C/M satisfy the C/M row condition. -/
theorem IsOrthogonal.thetaLiftToCMTerms {E : ILS} (h : E.IsOrthogonal) (n : ℤ) :
    ∀ F ∈ ILS.thetaLiftToCMTerms E n, IsSymplectic F := by
  intro F hF
  simp only [ILS.thetaLiftToCMTerms] at hF
  split at hF
  · rename_i hs
    obtain rfl := List.mem_singleton.mp hF
    exact h.augment (h.augmentation_eq n) hs.1
  split at hF
  · cases E with
    | nil => simp at hF
    | cons pq rest =>
      rcases List.mem_append.mp hF with hl | hr
      · split at hl
        · obtain rfl := List.mem_singleton.mp hl
          exact (h.replace_head _).augment rfl le_rfl
        · simp at hl
      · split at hr
        · obtain rfl := List.mem_singleton.mp hr
          exact (h.replace_head _).augment rfl le_rfl
        · simp at hr
  · simp at hF

/-- The D → C lift preserves the required row conditions. -/
theorem IsOrthogonal.thetaLift_DC {E : ILS} (h : E.IsOrthogonal) (n : ℤ) :
    ∀ F ∈ ILS.thetaLift_DC E n, IsSymplectic F := by
  intro F hF
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hF
  exact (h.thetaLiftToCMTerms n G hG).charTwistCM _

/-- The corrected B → M lift preserves the required row conditions. -/
theorem IsOrthogonal.thetaLift_BM {E : ILS} (h : E.IsOrthogonal) (n : ℤ) :
    ∀ F ∈ ILS.thetaLift_BM E n, IsSymplectic F := by
  intro F hF
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hF
  exact (h.thetaLiftToCMTerms n G hG).charTwistCM _

/-- The C → D lift preserves the required row conditions. -/
theorem IsSymplectic.thetaLift_CD {E : ILS} (h : E.IsSymplectic) (p q : ℤ) :
    ∀ F ∈ ILS.thetaLift_CD E p q, IsOrthogonal F := by
  intro F hF
  simp only [ILS.thetaLift_CD] at hF
  split at hF
  · obtain rfl := List.mem_singleton.mp hF
    exact (h.charTwistCM _).augment _
  · simp at hF

/-- The M → B lift preserves the required row conditions for either extension of B. -/
theorem IsSymplectic.thetaLift_MB {E : ILS} (h : E.IsSymplectic) (p q : ℤ) :
    ∀ F ∈ ILS.thetaLift_MB E p q, IsOrthogonal F := by
  intro F hF
  simp only [ILS.thetaLift_MB] at hF
  split at hF
  · obtain rfl := List.mem_singleton.mp hF
    exact (h.charTwistCM _).augment _
  · simp at hF

end ILS

/-- Adjacent types in either order of descent. In particular M allows B⁺ and B⁻. -/
def RootType.IsLiftFrom (target source : RootType) : Prop :=
  source = target.dualDescent ∨ target = source.dualDescent

/-- The input has the correct dual type and the C/M target has balanced signature. -/
def ACStepData.Compatible (d : ACStepData) (source : RootType) : Prop :=
  d.γ.IsLiftFrom source ∧ ((d.γ = .C ∨ d.γ = .M) → d.p = d.q)

/-- Either choice of B has the row conditions of the default orthogonal descent of M. -/
theorem ILS.ValidFor.of_isLiftFrom {E : ILS} {source target : RootType}
    (h : E.ValidFor source) (hd : target.IsLiftFrom source) : E.ValidFor target.dualDescent := by
  rcases hd with rfl | rfl
  · exact h
  · cases source <;> exact h

/-- A twist of orthogonal diagrams preserves the row conditions on every summand. -/
theorem ACResult.twistBD_valid (ac : ACResult) (tp tn : ℤ)
    (h : ∀ r ∈ ac, ILS.IsOrthogonal r.2) :
    ∀ r ∈ ac.twistBD tp tn, ILS.IsOrthogonal r.2 := by
  intro r hr
  obtain ⟨⟨c, E⟩, he, rfl⟩ := List.mem_map.mp hr
  exact (h _ he).twistBD _ _

/-- Termwise theta lifting changes the row conditions to those of its target. -/
theorem ACResult.thetaLift_valid (ac : ACResult) (γ : RootType) (p q : ℤ)
    (h : ∀ r ∈ ac, ILS.ValidFor r.2 γ.dualDescent) :
    ∀ r ∈ ac.thetaLift γ p q, ILS.ValidFor r.2 γ := by
  intro r hr
  simp only [ACResult.thetaLift, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨⟨c, E⟩, hm, F, hF, rfl⟩ := hr
  have hE := h _ hm
  cases γ with
  | C => exact ILS.IsOrthogonal.thetaLift_DC hE p F hF
  | M => exact ILS.IsOrthogonal.thetaLift_BM hE p F hF
  | D => exact ILS.IsSymplectic.thetaLift_CD hE p q F hF
  | Bplus | Bminus => exact ILS.IsSymplectic.thetaLift_MB hE p q F hF

/-- The full step, including the two optional twists, preserves the row conditions. -/
theorem AC.step_valid (ac : ACResult) (γ : RootType) (p q : ℤ) (ε_τ ε_wp : Fin 2)
    (ha : ∀ r ∈ ac, ILS.ValidFor r.2 γ.dualDescent) :
    ∀ r ∈ AC.step ac γ p q ε_τ ε_wp, ILS.ValidFor r.2 γ := by
  let source := if γ = .C ∨ γ = .M then
    if ε_wp = 1 then ac.twistBD (-1) (-1) else ac
    else ac
  have hs : ∀ r ∈ source, ILS.ValidFor r.2 γ.dualDescent := by
    unfold source
    split
    · rename_i hγ
      split
      · rcases hγ with rfl | rfl <;> exact ac.twistBD_valid _ _ ha
      · exact ha
    · exact ha
  have ht := ACResult.thetaLift_valid source γ p q hs
  change ∀ r ∈ (if (γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) ∧ ε_τ = 1 then
    (source.thetaLift γ p q).twistBD 1 (-1) else source.thetaLift γ p q), ILS.ValidFor r.2 γ
  split
  · rename_i hγ
    rcases hγ.1 with rfl | rfl | rfl <;> exact ACResult.twistBD_valid _ _ _ ht
  · exact ht

/-- Each surviving component of a compatible step is valid and has the requested signature. -/
theorem AC.step_valid_sign (ac : ACResult) (γ : RootType) (d : ACStepData)
    (h : d.Compatible γ) (ha : ∀ r ∈ ac, ILS.ValidFor r.2 γ) :
    ∀ r ∈ AC.step ac d.γ d.p d.q d.ε_τ d.ε_wp,
      ILS.ValidFor r.2 d.γ ∧ ILS.sign r.2 = (d.p, d.q) := by
  have hs : ∀ r ∈ ac, ILS.ValidFor r.2 d.γ.dualDescent :=
    fun r hr ↦ (ha r hr).of_isLiftFrom h.1
  intro r hr
  refine ⟨AC.step_valid ac _ _ _ _ _ hs r hr, ?_⟩
  by_cases hγ : d.γ = .C ∨ d.γ = .M
  · have ho : ∀ t ∈ ac, ILS.IsOrthogonal t.2 := by
      rcases hγ with e | e <;> rw [e] at hs <;> exact hs
    rw [← h.2 hγ] at hr ⊢
    exact AC.step_sign_CM_of_isOrthogonal ac _ hγ _ _ _ ho r hr
  · cases e : d.γ with
    | C | M => simp [e] at hγ
    | D => rw [e] at hr; exact AC.step_sign_D _ _ _ _ _ r hr
    | Bplus => rw [e] at hr; exact AC.step_sign_Bplus _ _ _ _ _ r hr
    | Bminus => rw [e] at hr; exact AC.step_sign_Bminus _ _ _ _ _ r hr

namespace AC

/-- All steps are compatible, in the inner-first order of the recursion. -/
def Compatible : RootType → List ACStepData → Prop
  | _, [] => True
  | γ, d :: ds => d.Compatible γ ∧ Compatible d.γ ds

/-- The type of the last step, or the base type for an empty chain. -/
def finalType : RootType → List ACStepData → RootType
  | γ, [] => γ
  | _, d :: ds => finalType d.γ ds

/-- The signature attached to the initial diagram. -/
def baseSign : RootType → ℤ × ℤ
  | .Bplus => (1, 0)
  | .Bminus => (0, 1)
  | .C | .D | .M => (0, 0)

/-- Last target signature, defaulting to the signature of the base. -/
def finalSign (γ : RootType) (chain : List ACStepData) : ℤ × ℤ :=
  chain.foldl (fun _ d ↦ (d.p, d.q)) (baseSign γ)

/-- The same chain can be used to compare the corrected and published labelings. -/
theorem Compatible.isLiftChain {γ : RootType} {ds : List ACStepData} (h : Compatible γ ds) :
    IsLiftChain γ ds (finalType γ ds) := by
  induction ds generalizing γ with
  | nil => exact .nil γ
  | cons d ds ih =>
    rw [Compatible] at h
    refine .cons ?_ (ih h.2)
    rcases h.1.1 with hγ | hγ
    · exact .inl hγ
    · rw [hγ]
      cases γ <;> simp [RootType.dualDescent]

/-- All initial diagrams satisfy their marked row conditions. -/
theorem base_valid (γ : RootType) : ∀ r ∈ base γ, ILS.ValidFor r.2 γ := by
  intro r hr
  cases γ <;> simp only [base, List.mem_singleton] at hr <;> subst r <;>
    simp [ILS.ValidFor, ILS.IsOrthogonal, ILS.IsSymplectic]

private theorem foldl_valid_sign (γ : RootType) (ds : List ACStepData) (h : Compatible γ ds)
    (ac : ACResult) (sig : ℤ × ℤ)
    (ha : ∀ r ∈ ac, ILS.ValidFor r.2 γ ∧ ILS.sign r.2 = sig) :
    ∀ r ∈ ds.foldl (fun a d ↦ step a d.γ d.p d.q d.ε_τ d.ε_wp) ac,
      ILS.ValidFor r.2 (finalType γ ds) ∧
      ILS.sign r.2 = ds.foldl (fun _ d ↦ (d.p, d.q)) sig := by
  induction ds generalizing γ ac sig with
  | nil => exact ha
  | cons d ds ih =>
    rw [Compatible] at h
    exact ih d.γ h.2 _ _ (step_valid_sign ac γ d h.1 fun r hr ↦ (ha r hr).1)

/-- Every surviving summand of the actual recursive AC has valid rows and final signature. -/
theorem fold_valid_sign (γ : RootType) (chain : List ACStepData) (h : Compatible γ chain) :
    ∀ r ∈ fold γ chain, ILS.ValidFor r.2 (finalType γ chain) ∧
      ILS.sign r.2 = finalSign γ chain := by
  apply foldl_valid_sign γ chain h (base γ) (baseSign γ)
  intro r hr
  refine ⟨base_valid γ r hr, ?_⟩
  have hs := base_sign γ r hr
  cases γ <;> exact hs

/-- A nonempty chain ends at its outermost target type. -/
theorem finalType_append (γ : RootType) (chain : List ACStepData) (d : ACStepData) :
    finalType γ (chain ++ [d]) = d.γ := by
  induction chain generalizing γ with
  | nil => rfl
  | cons e ds ih => exact ih e.γ

/-- A nonempty chain ends at its outermost target signature. -/
theorem finalSign_append (γ : RootType) (chain : List ACStepData) (d : ACStepData) :
    finalSign γ (chain ++ [d]) = (d.p, d.q) := by
  rw [finalSign, List.foldl_append]
  rfl

/-- The validity and signature theorem with the outermost step displayed explicitly. -/
theorem fold_append_valid_sign (γ : RootType) (chain : List ACStepData) (d : ACStepData)
    (h : Compatible γ (chain ++ [d])) :
    ∀ r ∈ fold γ (chain ++ [d]), ILS.ValidFor r.2 d.γ ∧ ILS.sign r.2 = (d.p, d.q) := by
  simpa only [finalType_append, finalSign_append] using fold_valid_sign γ _ h

/-- Concatenating two compatible chains requires checking the type at their junction. -/
theorem compatible_append_iff (γ : RootType) (xs ys : List ACStepData) :
    Compatible γ (xs ++ ys) ↔ Compatible γ xs ∧ Compatible (finalType γ xs) ys := by
  induction xs generalizing γ with
  | nil => simp only [List.nil_append, Compatible, finalType, true_and]
  | cons d ds ih => simp only [List.cons_append, Compatible, finalType, ih, and_assoc]

end AC
