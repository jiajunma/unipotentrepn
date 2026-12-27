import CombUnipotent.CountingProof.ATowerPaperBuild
import CombUnipotent.CountingProof.APaperCount

/-! # Fixed-signature towers in Construction §12.2 -/

namespace BMSZ.TypeA.Tower
open Orbit Paper

variable {cv : Bool} {xs g b : DualPart} {T : Trace} {z : Signs} {E : SYD} {μ : YoungDiagram}

namespace OnBoxes

def pup (hg : Good cv μ.colLens) (f : PAPU μ) : PUP :=
  ⟨μ,cv,papUnitary μ f,hg⟩

theorem pup_descend (hg : Good cv μ.colLens) (f : PAPU μ) :
    (pup hg f).descend =
      pup (cv := next cv μ.colLens) (by rw [shift_cols]; exact hg.step μ.colLens_sorted)
        (descend f) := by
  simp only [pup,PUP.descend,descend,Equiv.apply_symm_apply]

theorem read_pup (hg : Good cv μ.colLens) (f : PAPU μ) :
    read? cv μ.colLens (pup hg f).tower = some (data f) :=
  read?_spec.mpr ⟨(pup hg f).shape_eq,rfl⟩

theorem allowed_box_iff (hg : Good cv μ.colLens) :
    Allowed cv μ.colLens T ↔ ∃! f : PAPU μ, (pup hg f).tower = T := by
  constructor
  · intro ha
    obtain ⟨E,⟨he,ht⟩,_⟩ := allowed_iff.mp ha
    let e := (papUnitary μ).trans (unitaryEquiv μ)
    let f := e.symm ⟨E,he⟩
    have hf : data f = E := congrArg Subtype.val (e.apply_symm_apply ⟨E,he⟩)
    refine ⟨f,?_,?_⟩
    · change levels cv (data f) = T
      rw [hf,ht]
    · intro u hu
      have h := read_pup hg u
      rw [hu] at h
      exact e.injective (Subtype.ext ((Option.some.inj (h.symm.trans
        (read?_spec.mpr ⟨he,ht⟩))).trans hf.symm))
  · rintro ⟨f,rfl,_⟩
    exact allowed_iff.mpr ⟨data f,read?_spec.mp (read_pup hg f),fun _ h ↦
      Option.some.inj ((read?_spec.mpr h).symm.trans (read_pup hg f))⟩

theorem pup_head (hg : Good cv μ.colLens) (f : PAPU μ) :
    (pup hg f).tower.head? = some (cv,signature (extend f.val)) := by
  change (levels cv (data f)).head? = _
  rw [levels_head,data,pap_signature]

end OnBoxes

/-- The actual group lists obtained from the signed diagrams. -/
def traces (cv : Bool) (xs : DualPart) (z : Signs) : List Trace :=
  (unitaryList cv xs z).map (levels cv)

theorem traces_nodup (cv : Bool) (xs : DualPart) (z : Signs) :
    (traces cv xs z).Nodup :=
  (unitaryList_nodup cv xs z).map (fun _ _ h ↦ (levels_inj h).2)

theorem traces_card (cv : Bool) (xs : DualPart) (z : Signs) :
    (traces cv xs z).toFinset.card = unitaryCount cv xs z := by
  rw [List.toFinset_card_of_nodup (traces_nodup ..),traces,List.length_map]
  rfl

theorem mem_traces_split (hs : xs.SortedGE) (h : Split xs (required cv xs) g b) :
    T ∈ traces cv xs z ↔
      Allowed cv g T ∧ ∃ w, T.head? = some (cv,w) ∧ addPair w b.sum = z := by
  rw [traces,unitaryList_split hs h,List.mem_map]
  constructor
  · rintro ⟨E,he,rfl⟩
    obtain ⟨hc,hz⟩ := (fixedList_mem h.sortedG _ _).mp he
    rw [← hc]
    exact ⟨allowed_levels cv E,E.sig,levels_head ..,hz⟩
  · rintro ⟨ha,w,hh,hz⟩
    obtain ⟨E,⟨hc,rfl⟩,_⟩ := allowed_iff.mp ha
    rw [levels_head,Option.some.injEq,Prod.mk.injEq] at hh
    rw [← hh.2] at hz
    exact ⟨E,(fixedList_mem h.sortedG _ _).mpr ⟨hc,hz⟩,rfl⟩

theorem mem_traces (hs : xs.SortedGE) :
    T ∈ traces cv xs z ↔
      ∃ g b, Split xs (required cv xs) g b ∧ b.sum ≤ z.1 ∧ b.sum ≤ z.2 ∧
        Allowed cv g T ∧ T.head? = some (cv,residual z b.sum) := by
  constructor
  · intro hm
    have h : Paired xs (required cv xs) := by
      by_contra hn
      simp [traces,unitaryList,hn] at hm
    obtain ⟨ha,w,hh,hw⟩ := (mem_traces_split hs (h.split hs)).mp hm
    subst z
    exact ⟨_,_,h.split hs,by simp [addPair],by simp [addPair],ha,by
      simpa [residual,addPair] using hh⟩
  · rintro ⟨g,b,h,hp,hq,ha,hh⟩
    exact (mem_traces_split hs h).mpr ⟨ha,_,hh,(add_iff hp hq).mpr rfl⟩

theorem mem_traces_good (hs : xs.SortedGE) (hg : Good cv xs) :
    T ∈ traces cv xs z ↔ Allowed cv xs T ∧ T.head? = some (cv,z) := by
  have h : Split xs (required cv xs) xs [] :=
    ⟨hs,List.Pairwise.sortedGE (by simp),hg,by simp,glRaw_nil hs⟩
  rw [mem_traces_split hs h]
  have he (w : Signs) : addPair w [].sum = w := rfl
  simp only [he,exists_eq_right]

theorem mem_traces_boxes (hg : Good cv μ.colLens) :
    T ∈ traces cv μ.colLens z ↔
      ∃! f : PAPU μ, signature (extend f.val) = z ∧ (OnBoxes.pup hg f).tower = T := by
  rw [mem_traces_good μ.colLens_sorted hg,OnBoxes.allowed_box_iff hg]
  constructor
  · rintro ⟨⟨f,hf,hu⟩,hh⟩
    rw [← hf,OnBoxes.pup_head,Option.some.injEq,Prod.mk.injEq] at hh
    exact ⟨f,⟨hh.2,hf⟩,fun u h ↦ hu u h.2⟩
  · rintro ⟨f,⟨h₁,rfl⟩,_⟩
    refine ⟨(OnBoxes.allowed_box_iff hg).mp ?_,by rw [OnBoxes.pup_head,h₁]⟩
    by_contra hn
    have he := read?_none.mpr hn
    rw [OnBoxes.read_pup] at he
    contradiction

/-- Test a proposed full trace, without enumerating alternative paintings. -/
def decode? (cv : Bool) (xs : DualPart) (z : Signs) (T : Trace) : Option SYD :=
  let p := required cv xs
  if UInput xs z ∧ Paired xs p then
    (read? cv (parityRows xs p) T).filter fun E ↦ addPair (SYD.sig E) (halfOther xs p).sum = z
  else none

theorem decode?_spec :
    decode? cv xs z T = some E ↔ UInput xs z ∧ E ∈ unitaryList cv xs z ∧ levels cv E = T := by
  by_cases h : UInput xs z
  · by_cases hp : Paired xs (required cv xs)
    · simp only [decode?,h,hp,and_self,ite_true,unitaryList,Option.filter_eq_some_iff,
        read?_spec,fixedList_mem (parityRows_sorted h.1.1 _),decide_eq_true_eq,true_and]
      tauto
    · simp [decode?,h,hp,unitaryList]
  · simp [decode?,h]

theorem decode?_accept :
    (∃ E, decode? cv xs z T = some E) ↔ UInput xs z ∧ T ∈ traces cv xs z := by
  simp only [decode?_spec,traces,List.mem_map,exists_and_left]

theorem checked_traces {k : ℕ} :
    unitaryCount? cv xs z = some k ↔
      UInput xs z ∧ (traces cv xs z).toFinset.card = k := by
  rw [traces_card]
  by_cases h : UInput xs z
  · simp [unitaryCount?_valid h,h]
  · simp [unitaryCount?,h]

end BMSZ.TypeA.Tower
