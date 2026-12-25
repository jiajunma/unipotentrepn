import CombUnipotent.CountingProof.WeylShapes

/-! # The metaplectic quotient and the two lifts in Counting Lemma 8.4 -/

namespace DualPart.Weyl
open BMSZ.Counting (Branch branch)

variable {xs : DualPart} {k : ℕ}

def imageM (xs : DualPart) (w : Selected xs .M) :=
  forgetOrder (shapes xs .M w.val)

abbrev Classes (xs : DualPart) := Set.range (imageM xs)

/-- Choose the representative omitting k, for any primitive position k. -/
abbrev Representatives (xs : DualPart) (k : ℕ) :=
  {u : PPSet // u ⊆ (primitivePairs xs .M).erase k}

def includeRep (r : Representatives xs k) : Selected xs .M :=
  ⟨r.val,Finset.mem_powerset.mpr (Finset.subset_erase.mp r.prop).1⟩

theorem omit_position (r : Representatives xs k) : k ∉ r.val :=
  (Finset.subset_erase.mp r.prop).2

def opposite (u : Selected xs .M) : Selected xs .M :=
  ⟨compl xs u.val,compl_selected _ _⟩

@[simp] theorem opposite_opposite (u : Selected xs .M) : opposite (opposite u) = u :=
  Subtype.ext (compl_invol u.prop)

theorem opposite_image (h : GoodParity xs .M) (u : Selected xs .M) :
    imageM xs (opposite u) = imageM xs u :=
  (unordered_M h (compl_selected _ _) u.prop).mpr (Or.inr rfl)

def chooseRep (u : Selected xs .M) (k : ℕ) : Representatives xs k :=
  if hk : k ∈ u.val then
    ⟨compl xs u.val,Finset.subset_erase.mpr ⟨Finset.sdiff_subset,by simp [compl,hk]⟩⟩
  else
    ⟨u.val,Finset.subset_erase.mpr ⟨Finset.mem_powerset.mp u.prop,hk⟩⟩

def restoreOrder (t : Representatives xs k × Bool) : Selected xs .M :=
  if t.2 then opposite (includeRep t.1) else includeRep t.1

theorem include_choose (u : Selected xs .M) (k : ℕ) :
    includeRep (chooseRep u k) = if k ∈ u.val then opposite u else u := by
  unfold chooseRep
  split <;> simp_all [includeRep,opposite]

theorem rep_inj : Function.Injective (includeRep (xs := xs) (k := k)) :=
  fun _ _ he ↦ Subtype.ext (congrArg (fun a : Selected xs .M ↦ a.val) he)

theorem mem_opposite (hk : k ∈ primitivePairs xs .M) (r : Representatives xs k) :
    k ∈ (opposite (includeRep r)).val := Finset.mem_sdiff.mpr ⟨hk,omit_position r⟩

def orderEquiv (hk : k ∈ primitivePairs xs .M) :
    Selected xs .M ≃ Representatives xs k × Bool where
  toFun u := (chooseRep u k,decide (k ∈ u.val))
  invFun := restoreOrder
  left_inv u := by
    by_cases hm : k ∈ u.val <;> simp [restoreOrder,include_choose,hm]
  right_inv t := by
    rcases t with ⟨r,b⟩
    have hn : k ∉ (includeRep r).val := omit_position r
    have hm := mem_opposite hk r
    cases b <;> apply Prod.ext
    · apply rep_inj
      simp [restoreOrder,include_choose,hn]
    · simp [restoreOrder,hn]
    · apply rep_inj
      simp [restoreOrder,include_choose,hm]
    · simp [restoreOrder,hm]

def classOf (r : Representatives xs k) : Classes xs :=
  ⟨imageM xs (includeRep r),includeRep r,rfl⟩

theorem class_bijective (h : GoodParity xs .M) (hk : k ∈ primitivePairs xs .M) :
    Function.Bijective (classOf (xs := xs) (k := k)) := by
  constructor
  · intro u v he
    have ht := (unordered_M h (includeRep u).prop (includeRep v).prop).mp
      (congrArg Subtype.val he)
    rcases ht with hh|hh
    · exact Subtype.ext hh
    · exact (omit_position u (show k ∈ (includeRep u).val by rw [hh]; exact mem_opposite hk v)).elim
  · rintro ⟨_,u,rfl⟩
    refine ⟨chooseRep u k,Subtype.ext ?_⟩
    change imageM xs (includeRep _) = _
    rw [include_choose]
    split
    · exact opposite_image h u
    · rfl

noncomputable def classEquiv (h : GoodParity xs .M) (hk : k ∈ primitivePairs xs .M) :
    Representatives xs k ≃ Classes xs :=
  Equiv.ofBijective _ (class_bijective h hk)

/-- Every unordered shape has two lifts, including the one with empty selection. -/
noncomputable def lifts (h : GoodParity xs .M) (hk : k ∈ primitivePairs xs .M) :
    Selected xs .M ≃ Classes xs × Bool :=
  (orderEquiv hk).trans (Equiv.prodCongr (classEquiv h hk) (Equiv.refl _))

theorem lifts_first (h : GoodParity xs .M) (hk : k ∈ primitivePairs xs .M)
    (u : Selected xs .M) : (lifts h hk u).1.val = imageM xs u := by
  change imageM xs (includeRep (chooseRep u k)) = _
  rw [include_choose]
  split
  · exact opposite_image h u
  · rfl

theorem lifts_opposite (h : GoodParity xs .M) (hk : k ∈ primitivePairs xs .M)
    (u : Selected xs .M) : lifts h hk (opposite u) = ((lifts h hk u).1,!(lifts h hk u).2) := by
  apply Prod.ext
  · apply Subtype.ext
    simp only [lifts_first,opposite_image h]
  · change decide (k ∈ compl xs u.val) = !(decide (k ∈ u.val))
    simp [compl,hk]

theorem classes_card (h : GoodParity xs .M) (hk : k ∈ primitivePairs xs .M) :
    Nat.card (Classes xs) = 2 ^ ((primitivePairs xs .M).card - 1) := by
  rw [Nat.card_congr (classEquiv h hk).symm]
  let t := (primitivePairs xs .M).erase k
  have e : Representatives xs k ≃ {u // u ∈ t.powerset} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powerset,
    Finset.card_erase_of_mem hk]

theorem classes_empty (hp : primitivePairs xs .M = ∅) :
    Nat.card (Classes xs) = 1 ∧ Nat.card (Selected xs .M) = 1 := by
  have hs : Nat.card (Selected xs .M) = 1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,card_selections,hp]
    rfl
  refine ⟨?_,hs⟩
  obtain ⟨hi,⟨t⟩⟩ := Nat.card_eq_one_iff_unique.mp hs
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩,⟨⟨imageM xs t,t,rfl⟩⟩⟩
  rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
  rw [hi.allEq a b]

/-- The rank in (8.5) is even whenever the two diagrams coincide. -/
theorem equal_rank (h : OrbitInput xs .M) (hp : primitivePairs xs .M = ∅) :
    xs.sum / 2 = 2 * (shapes xs .M ∅).1.card := by
  have he : ∅ ∈ selections xs .M := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hd := (diagonal_M h.parity he).mpr hp
  have hs := shapes_dimension h he
  rw [← hd,show oddDimension .M = 0 from rfl,orbitDim] at hs
  omega

theorem type_I (h : OrbitInput xs .M) (hp : primitivePairs xs .M = ∅) :
    branch (xs.sum / 2) 0 = .I ↔ (shapes xs .M ∅).1.card % 2 = 0 := by
  rw [equal_rank h hp]
  simp [branch,eq_comm]

end DualPart.Weyl
