import CombUnipotent.MYD.Compute

/-!
# Multiplicity freeness for (11.2)

Forget the character on every row, keeping the two signed-row multiplicities.
At fixed source signature, all rows except the first determine that first row.
This makes the images of distinct signed diagrams disjoint even at a split lift.
-/

namespace ILS

/-- The image in SYD, in the same length order as the input. -/
def unmark (E : ILS) : List (ℕ × ℕ) := E.map fun (x,y) ↦ (x.natAbs, y.natAbs)

theorem unmark_T (E : ILS) (j : ℤ) : (E.charTwistCM j).unmark = E.unmark := by
  apply List.ext_getElem
  · simp [unmark, charTwistCM]
  · intro i hi hj
    simp only [unmark, charTwistCM, List.getElem_map, List.getElem_mapIdx]
    exact Prod.ext (charTwistCMRow_natAbs j i _).1 (charTwistCMRow_natAbs j i _).2

theorem unmark_twist (E : ILS) {p q : ℤ} (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) :
    (E.twistBD p q).unmark = E.unmark := by
  apply List.ext_getElem
  · simp [unmark, twistBD]
  · intro i hi hj
    simp only [unmark, twistBD, List.getElem_map, List.getElem_mapIdx]
    exact Prod.ext (twistBDRow_natAbs i p q _ hp hq).1 (twistBDRow_natAbs i p q _ hp hq).2

theorem signAux_of_unmark {E F : ILS} (h : E.unmark = F.unmark) (k : ℕ) :
    E.signAux k = F.signAux k := by
  induction E generalizing k F with
  | nil => cases F <;> simp_all [unmark]
  | cons x E ih =>
    cases F with
    | nil => simp [unmark] at h
    | cons y F =>
      simp only [unmark, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      rw [signAux, signAux, signRow_natAbs _ _ _ h.1.1 h.1.2, ih h.2]

theorem unmark_of_tail {E F : ILS} (hlen : E.length = F.length)
    (hs : E.sign = F.sign) (ht : E.unmark.tail = F.unmark.tail) :
    E.unmark = F.unmark := by
  cases E with
  | nil => cases F <;> simp_all
  | cons x E =>
    cases F with
    | nil => simp at hlen
    | cons y F =>
      change unmark E = unmark F at ht
      rw [sign_eq_signAux, sign_eq_signAux, signAux, signAux, signAux_of_unmark ht] at hs
      simp [signRow] at hs
      simp only [← Int.natCast_natAbs] at hs
      have hx : x.1.natAbs = y.1.natAbs := by exact_mod_cast hs.1
      have hy : x.2.natAbs = y.2.natAbs := by exact_mod_cast hs.2
      exact congrArg₂ List.cons (Prod.ext hx hy) ht

private def Survives (E F : ILS) : Prop :=
  F.length = E.length + 1 ∧ F.unmark.tail.tail = E.unmark.tail

private theorem survives_terms {E F : ILS} {n : ℤ} (hf : F ∈ E.thetaLiftToCMTerms n) :
    Survives E F := by
  unfold thetaLiftToCMTerms at hf
  dsimp only at hf
  split at hf
  · obtain rfl := List.mem_singleton.mp hf
    exact ⟨rfl,rfl⟩
  split at hf
  · cases E with
    | nil => simp at hf
    | cons x xs =>
      rcases List.mem_append.mp hf with h|h <;> split at h <;> simp only [List.mem_singleton,
        List.not_mem_nil] at h <;> first | contradiction | subst F; exact ⟨rfl,rfl⟩
  · simp at hf

private theorem Survives.twist {E F : ILS} (h : Survives E F) (j : ℤ) :
    Survives E (F.charTwistCM j) := by
  exact ⟨by simpa [charTwistCM] using h.1, by rw [unmark_T, h.2]⟩

private theorem survives_lift {E F : ILS} {γ : RootType} {p q : ℤ}
    (hf : F ∈ E.thetaLift γ p q) : Survives E F := by
  cases γ with
  | C | M =>
    obtain ⟨G, hg, rfl⟩ := List.mem_map.mp hf
    exact (survives_terms hg).twist _
  | Bplus | Bminus | D =>
    simp only [thetaLift, thetaLift_MB, thetaLift_CD] at hf
    split at hf
    · obtain rfl := List.mem_singleton.mp hf
      exact ⟨by simp [augment, charTwistCM], by simp [augment, show
        ∀ (x : ℤ × ℤ) (E : ILS), (unmark (x :: E)).tail = E.unmark from fun _ _ ↦ rfl, unmark_T]⟩
    · simp at hf

theorem lift_unmark_recovers {E F U V : ILS} {γ : RootType} {p q : ℤ}
    (hu : U ∈ E.thetaLift γ p q) (hv : V ∈ F.thetaLift γ p q) (hs : E.sign = F.sign)
    (he : U.unmark = V.unmark) : E.unmark = F.unmark := by
  obtain ⟨hl,ht⟩ := survives_lift hu
  obtain ⟨hl',ht'⟩ := survives_lift hv
  have := congrArg List.length he
  simp only [unmark, List.length_map] at this
  exact unmark_of_tail (by omega) hs (by rw [← ht, ← ht', he])

end ILS

namespace ILS

private theorem split_distinct (E : ILS) (n : ℤ) :
    (E.thetaLiftToCMTerms n).Pairwise (fun a b ↦ unmark a ≠ unmark b) := by
  simp only [thetaLiftToCMTerms]
  split
  · simp
  split
  · cases E with
    | nil => simp
    | cons xy xs =>
      obtain ⟨x,y⟩ := xy
      dsimp only
      split_ifs <;> simp [augment, unmark]; omega
  · simp

theorem lift_distinct (E : ILS) (γ : RootType) (p q : ℤ) :
    (E.thetaLift γ p q).Pairwise (fun a b ↦ unmark a ≠ unmark b) := by
  cases γ with
  | C | M =>
    simp only [thetaLift, thetaLift_BM, thetaLift_DC, List.pairwise_map, unmark_T]
    exact split_distinct E p
  | D | Bplus | Bminus =>
    simp only [thetaLift, thetaLift_CD, thetaLift_MB]
    split <;> simp

end ILS

namespace ACResult

/-- Multiplicity freeness in §11.1, before removing trailing zero pairs. -/
def Simple (ac : ACResult) : Prop :=
  (∀ r ∈ ac, r.1 = 1) ∧ ac.Pairwise (fun x y ↦ ILS.unmark x.2 ≠ ILS.unmark y.2)

theorem Simple.multiplicityFree {ac : ACResult} (h : ac.Simple) : ac.MultiplicityFree := by
  rw [multiplicityFree_iff_pairwise]
  exact h.2.imp fun hne he ↦ hne (congrArg ILS.unmark he)

theorem Simple.twist {ac : ACResult} (h : ac.Simple) {p q : ℤ}
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) : (ac.twistBD p q).Simple := by
  simpa only [Simple, twistBD, List.forall_mem_map, List.pairwise_map, ILS.unmark_twist _ hp hq]
    using h

theorem Simple.lift {ac : ACResult} (h : ac.Simple) {s : ℤ × ℤ}
    (hs : ∀ r ∈ ac, ILS.sign r.2 = s) (γ : RootType) (p q : ℤ) :
    (ac.thetaLift γ p q).Simple := by
  constructor
  · intro r hr
    obtain ⟨u,hu,hu'⟩ := List.mem_flatMap.mp hr
    obtain ⟨F,_,rfl⟩ := List.mem_map.mp hu'
    exact h.1 u hu
  · rw [thetaLift, List.pairwise_flatMap]
    refine ⟨fun r _ ↦ List.pairwise_map.mpr (ILS.lift_distinct r.2 γ p q), ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hx y hy he
    have hs' := (hs _ (List.getElem_mem hi)).trans (hs _ (List.getElem_mem hj)).symm
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨V,hv,rfl⟩ := List.mem_map.mp hy
    exact List.pairwise_iff_getElem.mp h.2 i j hi hj hij
      (ILS.lift_unmark_recovers hu hv hs' he)

end ACResult

namespace AC

theorem step_simple {ac : ACResult} (h : ac.Simple) {s : ℤ × ℤ}
    (hs : ∀ r ∈ ac, ILS.sign r.2 = s) (d : ACStepData) :
    (step ac d.γ d.p d.q d.ε_τ d.ε_wp).Simple := by
  have hc := h.lift hs d.γ d.p d.q
  have ht : ∀ r ∈ ac.twistBD (-1) (-1), ILS.sign r.2 = s := by
    intro r hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact (ILS.twistBD_sign u.2 _ _ (.inr rfl) (.inr rfl)).trans (hs u hu)
  have hd := (h.twist (.inr rfl) (.inr rfl)).lift ht d.γ d.p d.q
  unfold step
  split_ifs <;> first
    | exact hc
    | exact hd
    | exact hc.twist (.inl rfl) (.inr rfl)
    | exact hd.twist (.inl rfl) (.inr rfl)

/-- Proposition 11.7 for the whole cycle of every compatible chain. -/
theorem fold_simple {γ : RootType} {ds : List ACStepData} (h : Compatible γ ds) :
    (fold γ ds).Simple := by
  induction ds using List.reverseRecOn with
  | nil => cases γ <;> simp [fold, base, ACResult.Simple]
  | append_singleton ds d ih =>
    have ht := ((compatible_append_iff _ _ _).mp h).1
    rw [fold, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact step_simple (ih ht) (fun r hr ↦ (fold_valid_sign γ ds ht r hr).2) d

end AC

theorem PBP.computeAC_simple {τ : PBP} {wp : PPSet} {ac : ACResult}
    (h : τ.computeAC wp = some ac) : ac.Simple := by
  obtain ⟨base, ts, _, _, hc, rfl⟩ := (computeAC_spec _ _ _).mp h
  exact AC.fold_simple (hc.followsTypes.compatible wp)

/-- Forget the marks and extend the sequence by zero, so that adding
trailing zero pairs to a representative never changes its signed diagram.
Index i records row length i+1. -/
def ILS.signedRows (E : ILS) (i : ℕ) := E.unmark.getD i (0,0)

theorem ILS.unmark_eq_of_signedRows {E F : ILS} (hl : E.length = F.length)
    (he : E.signedRows = F.signedRows) : E.unmark = F.unmark := by
  apply List.ext_getElem
  · simp [unmark, hl]
  · intro i hi hj
    simpa only [signedRows, List.getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] using congrFun he i

namespace ACResult

/-- The coefficient and support conditions in [BMSZ] §11.1. -/
def IsMultiplicityFree (ac : ACResult) : Prop :=
  (∀ r ∈ ac, r.1 = 1) ∧ ac.Pairwise (fun a b ↦ ILS.signedRows a.2 ≠ ILS.signedRows b.2)

theorem IsMultiplicityFree.sublist {ac sub : ACResult} (h : ac.IsMultiplicityFree)
    (hs : sub.Sublist ac) : sub.IsMultiplicityFree :=
  ⟨fun _ hr ↦ h.1 _ (hs.subset hr), h.2.sublist hs⟩

def Width (ac : ACResult) (n : ℕ) := ∀ r ∈ ac, (r.2 : ILS).length = n

theorem Width.twist {ac : ACResult} {n : ℕ} (h : ac.Width n) (p q : ℤ) :
    (ac.twistBD p q).Width n := by
  intro r hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  simpa only [ILS.twistBD, List.length_mapIdx] using h u hu

theorem Width.lift {ac : ACResult} {n : ℕ} (h : ac.Width n) (γ : RootType) (p q : ℤ) :
    (ac.thetaLift γ p q).Width (n+1) := by
  intro r hr
  obtain ⟨u,hu,hf⟩ := List.mem_flatMap.mp hr
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hf
  exact (ILS.survives_lift hF).1.trans (congrArg Nat.succ (h u hu))

theorem Width.step {ac : ACResult} {n : ℕ} (h : ac.Width n) (d : ACStepData) :
    (AC.step ac d.γ d.p d.q d.ε_τ d.ε_wp).Width (n+1) := by
  have a := h.lift d.γ d.p d.q
  have b := (h.twist (-1) (-1)).lift d.γ d.p d.q
  unfold AC.step
  split_ifs <;> first | exact a | exact b | exact a.twist 1 (-1) | exact b.twist 1 (-1)

theorem Simple.of_width {ac : ACResult} {n : ℕ} (h : ac.Simple) (hw : ac.Width n) :
    ac.IsMultiplicityFree := by
  refine ⟨h.1, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij he
  exact List.pairwise_iff_getElem.mp h.2 i j hi hj hij
    (ILS.unmark_eq_of_signedRows ((hw _ (List.getElem_mem hi)).trans
      (hw _ (List.getElem_mem hj)).symm) he)

end ACResult

namespace AC

theorem fold_width (γ : RootType) (ds : List ACStepData) :
    (fold γ ds).Width (((base γ).headD (0,[])).2.length + ds.length) := by
  induction ds using List.reverseRecOn with
  | nil => cases γ <;> simp [ACResult.Width, fold, base]
  | append_singleton ds d ih =>
    rw [fold, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, ← Nat.add_assoc]
    exact ih.step d

/-- The summands have coefficient one and distinct images in SYD, including
after extension by zero. This applies in particular to either split sublist. -/
theorem fold_isMultiplicityFree {γ : RootType} {ds : List ACStepData} (h : Compatible γ ds) :
    (fold γ ds).IsMultiplicityFree :=
  (fold_simple h).of_width (fold_width γ ds)

end AC

theorem PBP.computeAC_isMultiplicityFree {τ : PBP} {wp : PPSet} {ac : ACResult}
    (h : τ.computeAC wp = some ac) : ac.IsMultiplicityFree := by
  obtain ⟨base, ts, _, _, hc, rfl⟩ := (computeAC_spec _ _ _).mp h
  exact AC.fold_isMultiplicityFree (hc.followsTypes.compatible wp)
