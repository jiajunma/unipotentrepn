import CombUnipotent.CountingProof.LegacyDigits

/-! # Column offsets and the flattened suffixes in yield_cindex

An offset d in a group keeps its suffix starting at position d.
The construction includes zero and full offsets. Disjointness of the
index groups ensures that their concatenation remembers every choice.
-/

namespace BMSZ.Counting.LegacyDigits

abbrev Groups := List (List ℕ)

def sizes (groups : Groups) := groups.map List.length

def tails (groups : Groups) (digits : Digits) : Groups :=
  List.zipWith (fun g d ↦ g.drop d) groups digits

def select (groups : Groups) (digits : Digits) := (tails groups digits).flatten

def cIndices (groups : Groups) := (cDigits (sizes groups)).map (select groups)

variable {gs : Groups} {g d e a : Digits} {i j : ℕ}

@[simp] theorem select_nil (d : Digits) : select [] d = [] := by
  cases d <;> rfl

@[simp] theorem select_cons (g : Digits) (gs : Groups) (i : ℕ) (d : Digits) :
    select (g :: gs) (i :: d) = g.drop i ++ select gs d := by
  simp [select,tails]

theorem select_zeros (gs : Groups) : select gs (zeros (sizes gs)) = gs.flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [show zeros (sizes (g :: gs)) = 0 :: zeros (sizes gs) from rfl,select_cons,ih]
    simp

theorem select_last (gs : Groups) : select gs (sizes gs) = [] := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [show sizes (g :: gs) = g.length :: sizes gs from rfl,select_cons,ih]
    simp

theorem select_sublist (gs : Groups) (d : Digits) :
    (select gs d).Sublist gs.flatten := by
  induction gs generalizing d with
  | nil => simp
  | cons g gs ih =>
    cases d with
    | nil => exact List.nil_sublist _
    | cons i d =>
      rw [select_cons,List.flatten_cons]
      exact (List.drop_sublist _ _).append (ih d)

theorem select_nodup (hg : gs.flatten.Nodup) (d : Digits) :
    (select gs d).Nodup := hg.sublist (select_sublist _ _)

/-- Recover the selected suffix in the first group. -/
theorem select_first (hg : (g :: gs).flatten.Nodup) (i : ℕ) (d : Digits) :
    (select (g :: gs) (i :: d)).filter (fun x ↦ decide (x ∈ g)) = g.drop i := by
  have hdis := List.disjoint_of_nodup_append (show (g ++ gs.flatten).Nodup from hg)
  rw [select_cons,List.filter_append,List.filter_eq_self.mpr ?_,
    List.filter_eq_nil_iff.mpr ?_,List.append_nil]
  · intro x hx
    simp only [decide_eq_true_eq]
    exact fun h ↦ List.disjoint_left.mp hdis h ((select_sublist gs d).subset hx)
  · intro x hx
    exact decide_eq_true ((List.drop_sublist _ _).subset hx)

theorem select_inj (hg : gs.flatten.Nodup) (hd : Valid d (sizes gs))
    (he : Valid e (sizes gs)) (h : select gs d = select gs e) : d = e := by
  induction gs generalizing d e with
  | nil => cases hd; cases he; rfl
  | cons g gs ih =>
    change List.Forall₂ _ d (g.length :: sizes gs) at hd
    change List.Forall₂ _ e (g.length :: sizes gs) at he
    cases hd with
    | @cons i _ d _ hi hd =>
      cases he with
      | @cons j _ e _ hj he =>
        have hh : g.drop i = g.drop j := by rw [← select_first hg i d,h,select_first hg j e]
        have hl := congrArg List.length hh
        rw [List.length_drop,List.length_drop] at hl
        have hij : i = j := by omega
        subst j
        rw [select_cons,select_cons,List.append_cancel_left_eq] at h
        have ht := (List.nodup_append'.mp (show (g ++ gs.flatten).Nodup from hg)).2.1
        exact congrArg (i :: ·) (ih ht hd he h)

theorem mem_cIndices :
    a ∈ cIndices gs ↔ ∃ d, Valid d (sizes gs) ∧ select gs d = a := by
  simp only [cIndices,List.mem_map,mem_cDigits,Valid]

theorem nodup_cIndices (hg : gs.flatten.Nodup) : (cIndices gs).Nodup :=
  (nodup_cDigits _).map_on fun _ hd _ he h ↦
    select_inj hg (mem_cDigits.mp hd) (mem_cDigits.mp he) h

theorem length_cIndices (gs : Groups) :
    (cIndices gs).length = (gs.map fun g ↦ g.length+1).prod := by
  rw [cIndices,List.length_map,length_cDigits]
  simp [sizes,Function.comp_def]

theorem tails_suffixes (hd : Valid d (sizes gs)) :
    List.Forall₂ List.IsSuffix (tails gs d) gs := by
  induction gs generalizing d with
  | nil => cases hd; exact .nil
  | cons g gs ih =>
    change List.Forall₂ _ d (g.length :: sizes gs) at hd
    cases hd with
    | @cons i _ d _ hi hd =>
      exact .cons ⟨g.take i,List.take_append_drop i g⟩ (ih hd)

theorem of_suffixes {ss : Groups} (hs : List.Forall₂ List.IsSuffix ss gs) :
    ∃ d, Valid d (sizes gs) ∧ tails gs d = ss := by
  induction hs with
  | nil => exact ⟨[],.nil,rfl⟩
  | @cons s g ss gs h hs ih =>
    obtain ⟨p,rfl⟩ := h
    obtain ⟨d,hd,he⟩ := ih
    refine ⟨p.length :: d,.cons (by simp) hd,?_⟩
    change (p ++ s).drop p.length :: tails gs d = _
    simp [he]

theorem mem_cIndices_iff_suffixes :
    a ∈ cIndices gs ↔ ∃ ss, List.Forall₂ List.IsSuffix ss gs ∧ ss.flatten = a := by
  rw [mem_cIndices]
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨_,tails_suffixes hd,rfl⟩
  · rintro ⟨ss,hs,rfl⟩
    obtain ⟨d,hd,rfl⟩ := of_suffixes hs
    exact ⟨d,hd,rfl⟩

theorem mem_select_cIndices (hd : Valid d (sizes gs)) :
    select gs d ∈ cIndices gs := mem_cIndices.mpr ⟨_,hd,rfl⟩

theorem select_unique (hg : gs.flatten.Nodup) (ha : a ∈ cIndices gs) :
    ∃! d, Valid d (sizes gs) ∧ select gs d = a := by
  obtain ⟨d,hd,rfl⟩ := mem_cIndices.mp ha
  exact ⟨d,⟨hd,rfl⟩,fun _ he ↦ select_inj hg he.1 hd he.2⟩

noncomputable def columns (hg : gs.flatten.Nodup) :
    {d // Valid d (sizes gs)} ≃ {a // a ∈ cIndices gs} := by
  refine Equiv.ofBijective (fun d ↦ ⟨select gs d.val,mem_select_cIndices d.property⟩) ⟨?_,?_⟩
  · intro d e h
    exact Subtype.ext (select_inj hg d.property e.property (congrArg Subtype.val h))
  · intro a
    obtain ⟨d,hd,he⟩ := mem_cIndices.mp a.property
    exact ⟨⟨d,hd⟩,Subtype.ext he⟩

theorem columns_apply (hg : gs.flatten.Nodup) (d : {d // Valid d (sizes gs)}) :
    (columns hg d).val = select gs d.val := rfl

/-! A zero maximum has one possible value and never becomes a pivot. -/

def trim : Digits → Digits → Digits
  | b :: bs, x :: ds => if b = 0 then trim bs ds else x :: trim bs ds
  | _, _ => []

private theorem trim_start (bs : Digits) :
    trim bs (Scan.start true bs) = Scan.start true (bs.filter (· != 0)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases hb : b = 0 <;>
      simp [Scan.start,zeros,List.replicate_succ,trim,hb] at ih ⊢ <;> exact ih

private theorem trim_step {bs ds : Digits} (h : Valid ds bs) :
    Scan.step true (bs.filter (· != 0)) (trim bs ds) =
      (Scan.step true bs ds).map (trim bs) := by
  induction h with
  | nil => rfl
  | @cons x b ds bs hx h ih =>
    by_cases hb : b = 0
    · obtain rfl : x = 0 := by omega
      subst b
      simp [trim,Scan.step,ih,Function.comp_def]
    · by_cases he : x = b
      · subst x
        simp [trim,Scan.step,hb,ih,Function.comp_def]
      · simp [trim,Scan.step,hb,he]

private theorem trim_trace {bs ds : Digits} {l : List Digits}
    (h : Valid ds bs) (t : Trace (Scan.step true bs) ds l) :
    Trace (Scan.step true (bs.filter (· != 0))) (trim bs ds) (l.map (trim bs)) := by
  induction t with
  | stop hs =>
    rw [List.map_singleton]
    exact .stop (by rw [trim_step h,hs]; rfl)
  | more hs _ ih =>
    have hr := Scan.next_rank true h
    simp only [hs] at hr
    rw [List.map_cons]
    exact .more (by rw [trim_step h,hs]; rfl) (ih hr.1)

private theorem trim_snoc {bs ds : Digits} (h : Valid ds bs) (x b : ℕ) :
    trim (bs ++ [b]) (ds ++ [x]) = trim bs ds ++ trim [b] [x] := by
  induction h with
  | nil => simp [trim]
  | @cons y c ds bs hy h ih =>
    by_cases hc : c = 0 <;> simp [trim,hc] at ih ⊢ <;> exact ih

theorem trim_reverse {bs ds : Digits} (h : Valid ds bs) :
    trim bs.reverse ds.reverse = (trim bs ds).reverse := by
  induction h with
  | nil => rfl
  | @cons x b ds bs hx h ih =>
    rw [List.reverse_cons,List.reverse_cons,trim_snoc (List.rel_reverse h),ih]
    by_cases hb : b = 0 <;> simp [trim,hb]

theorem cDigits_filter (bs : Digits) :
    cDigits (bs.filter (· != 0)) = (cDigits bs).map (trim bs) := by
  have ht := trim_trace (Scan.valid_start true bs.reverse) (Scan.trace true bs.reverse)
  rw [trim_start] at ht
  rw [cDigits,cDigits,← List.filter_reverse,← ht.unique (Scan.trace true _),
    List.map_map,List.map_map]
  apply List.map_congr_left
  intro ds hd
  exact (trim_reverse (((Scan.spec true bs.reverse).2.2 ds).mp hd)).symm.trans
    (by rw [List.reverse_reverse]; rfl)

theorem sizes_filter (gs : Groups) :
    sizes (gs.filter (· != [])) = (sizes gs).filter (· != 0) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simp [sizes] at ih ⊢ <;> exact ih

theorem select_trim (hd : Valid d (sizes gs)) :
    select (gs.filter (· != [])) (trim (sizes gs) d) = select gs d := by
  induction gs generalizing d with
  | nil => simp
  | cons g gs ih =>
    change List.Forall₂ _ d (g.length :: sizes gs) at hd
    cases hd with
    | @cons i _ d _ hi hd =>
      have ht := ih hd
      cases g <;> simp [sizes,trim] at ht ⊢ <;> exact ht

/-- Deleting the groups for missing heights preserves the actual yield order. -/
theorem cIndices_filter (gs : Groups) : cIndices (gs.filter (· != [])) = cIndices gs := by
  rw [cIndices,cIndices,sizes_filter,cDigits_filter,List.map_map]
  exact List.map_congr_left fun _ hd ↦ select_trim (mem_cDigits.mp hd)

end BMSZ.Counting.LegacyDigits
