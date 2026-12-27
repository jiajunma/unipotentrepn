import CombUnipotent.CountingProof.LegacyRecords
import CombUnipotent.CountingProof.LegacyVerify
import CombUnipotent.MYD.LegacyOrthogonalOutput
import CombUnipotent.MYD.CMDescentTotal

/-!
# The default descent loop on the special list

The input list comes from the direct shape call. B tests both labels and checks the
input before appending it. The loop passes no selection to descent. We identify the
returned pair of column tuples and its label with a genuine special painting.
-/

noncomputable section

namespace BMSZ.Construction.LegacyDescentCheck

open DualPart DualPart.Counting BMSZ.Orbit LegacySelection
open BMSZ.Counting.LegacySpecial
open BMSZ.Counting.LegacyTwist (packed packed_tuple tuple tuple_height)
open scoped Classical

variable {dp : DualPart} {γ : RootType} {τ : PBP} {x : ℕ}

abbrev Item := Tuples × RootType

def encode (τ : PBP) : Item := (packed τ,τ.γ)

def project (r : Record) : Item := (r.1,r.2.1)

theorem project_report (a : Item) : project (report a) = a := rfl

/-- On regular column tuples a pair of diagrams, if present, is unique by tuple_injective. -/
def Accepted (a : Item) : Prop :=
  ∃ P Q, a.1 = (tuple P,tuple Q) ∧ PBP.LegacyVerify.Raw a.2 P Q

theorem accepted (τ : PBP) : Accepted (encode τ) :=
  ⟨τ.P,τ.Q,packed_tuple τ,PBP.LegacyVerify.raw_of_pbp τ⟩

/-- The default calls in standalone.descent with the unused dpart argument suppressed. -/
def run (a : Item) : Item :=
  match a.2 with
  | .Bplus | .Bminus => callB a.2 a.1 none
  | .D => callD a.1 none
  | .C => CM.run false a.1 none
  | .M => CM.run true a.1 none

/-- Bounds for the direct subscripts in the B and D corrections. In D the second
input column controls both the test in the first column and the residual first word. -/
def Safe (a : Item) : Prop :=
  let p := a.1.1
  let r := (runNaive a.2 a.1).1.1
  (a.2 = .Bplus → (r.getD 0 []).length = (p.getD 0 []).length) ∧
  (a.2 = .D → (p.getD 1 []).length ≤ (p.getD 0 []).length ∧
    (r.getD 0 []).length = (p.getD 1 []).length)

theorem safe (τ : PBP) : Safe (encode τ) := by
  unfold Safe encode
  simp only [runNaive_eq]
  simp only [packed_tuple, tuple_height, τ.naive_P]
  constructor
  · intro h
    simp [PBP.nextShapeP,h,PBP.descentSide]
  · intro h
    exact ⟨τ.P.shape.colLen_anti _ _ (by decide),
      by simp [PBP.nextShapeP,h,PBP.descentSide,YoungDiagram.colLen_shiftLeft]⟩

private theorem no_choice (dp : DualPart) (γ : RootType) : ∅ ∈ selections dp γ :=
  Finset.mem_powerset.mpr (Finset.empty_subset _)

private theorem run_cm {b : Bool} (h : OrbitInput dp (cmLabel b))
    (ht : τ ∈ atSelection dp (cmLabel b) ∅) :
    CM.run b (packed τ) none = encode τ.descended := by
  let t : Paintings dp (cmLabel b) ∅ := ⟨τ,(mem_atSelection ..).mp ht⟩
  have he := (CM.run_direct_iff h.parity (no_choice ..) t none).mpr (by simp)
  rw [cmDescend,undoCM_of_absent _ _ (by simp)] at he
  exact he

private theorem run_b (h : OrbitInput (x :: dp) (bdLabel true))
    (hb : PBP.IsB τ.γ) (ht : Special (x :: dp) τ) :
    callB τ.γ (packed τ) none = encode τ.descended := by
  have ho : ordinary τ.γ = ordinary (bdLabel true) := by
    rcases hb with hb|hb <;> rw [hb] <;> rfl
  let t : BD (x :: dp) true ∅ := ⟨τ,mem_bdSpecial.mpr ⟨ho,ht⟩⟩
  have he := defaultB h (no_choice ..) t
  unfold trueOutput at he
  rw [bdDescend_of_absent h _ (by simp) t] at he
  exact he

private theorem run_d (h : OrbitInput (x :: dp) (bdLabel false))
    (hg : τ.γ = .D) (ht : Special (x :: dp) τ) :
    callD (packed τ) none = encode τ.descended := by
  have ho : ordinary τ.γ = ordinary (bdLabel false) := by rw [hg]; rfl
  let t : BD (x :: dp) false ∅ := ⟨τ,mem_bdSpecial.mpr ⟨ho,ht⟩⟩
  have he := defaultD h (no_choice ..) t
  unfold trueOutput at he
  rw [bdDescend_of_absent h _ (by simp) t] at he
  exact he

theorem packed_nil (ht : Special [] τ) : packed τ = ([],[]) := by
  obtain ⟨hp,hq⟩ := τ.depth_zero.mp ((special_nil _).mp ht)
  have hw : (⊥ : YoungDiagram).rowLen 0 = 0 := Nat.eq_zero_of_not_pos fun h ↦
    YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr h)
  rw [packed_tuple,tuple,tuple,hp,hq,hw]
  rfl

theorem empty_B (ht : Special [] τ) (hb : PBP.IsB τ.γ) :
    run (encode τ) = encode τ.descended ∧ encode τ.descended = (([],[]),.M) := by
  have hd := τ.isDescent_descended
  have hu := (special_nil _).mpr (hd.empty ((special_nil _).mp ht))
  rw [encode,encode,packed_nil ht,packed_nil hu,hd.label]
  rcases hb with h|h <;> rw [PBP.nextType] <;> simp [h,PBP.descentType] <;> rfl

theorem run_special (h : OrbitInput dp τ.γ) (ht : Special dp τ) (hs : τ.γ ≠ .D ∨ dp ≠ []) :
    run (encode τ) = encode τ.descended := by
  by_cases hb : PBP.IsB τ.γ
  · cases dp with
    | nil => exact (empty_B ht hb).1
    | cons x dp =>
      have he : ordinary τ.γ = ordinary .Bplus := by
        rcases hb with hg|hg <;> rw [hg]
        rfl
      have hm : OrbitInput (x :: dp) .Bplus := h.of_ordinary he
      have hu := run_b hm hb ht
      rcases hb with hg|hg <;> simp only [run,encode,hg] at hu ⊢ <;> exact hu
  cases hg : τ.γ with
  | Bplus => exact (hb (Or.inl hg)).elim
  | Bminus => exact (hb (Or.inr hg)).elim
  | C =>
    simp only [run,encode,hg]
    exact run_cm (b := false) (hg ▸ h) (by unfold Special at ht; rwa [hg] at ht)
  | M =>
    simp only [run,encode,hg]
    exact run_cm (b := true) (hg ▸ h) (by unfold Special at ht; rwa [hg] at ht)
  | D =>
    cases dp with
    | nil => exact ((hs.resolve_left (by simp [hg])) rfl).elim
    | cons x dp =>
      simp only [run,encode,hg]
      have hm : OrbitInput (x :: dp) .D := hg ▸ h
      exact run_d hm hg ht

theorem empty_M (h : OrbitInput [] τ.γ) (ht : Special [] τ) (hg : τ.γ = .M) :
    run (encode τ) = (([],[]),.Bplus) := by
  have hd := τ.isDescent_descended
  have he := (special_nil _).mp ht
  rw [run_special h ht (by simp [hg]), encode, packed_nil ((special_nil _).mpr (hd.empty he)),
    empty_M_label he hg hd]

/-- Strong validity on the prescribed descended shape. -/
def Genuine (dp : DualPart) (a : Item) : Prop :=
  ∃ τ, a = encode τ ∧ OrbitInput dp τ.γ ∧ Special dp τ ∧
    PBP.checkPaint τ.γ τ.P τ.Q = some τ

theorem Genuine.accepted {a : Item} (ha : Genuine dp a) : Accepted a := by
  obtain ⟨t,rfl,_⟩ := ha
  exact LegacyDescentCheck.accepted t

theorem genuine (h : OrbitInput dp τ.γ) (ht : Special dp τ) : Genuine dp (encode τ) :=
  ⟨τ,rfl,h,ht,(PBP.checkPaint_eq_some ..).mpr ⟨rfl,rfl,rfl⟩⟩

theorem genuine_output (h : OrbitInput dp τ.γ) (ht : Special dp τ)
    (hs : τ.γ ≠ .D ∨ dp ≠ []) :
    Genuine dp.tail (run (encode τ)) := by
  have hl : τ.γ.IsLiftFrom τ.descended.γ := by
    rw [τ.isDescent_descended.label]
    exact τ.isLiftFrom_nextType
  have ho : orbitDescent dp τ.γ = dp.tail := by
    cases dp with
    | cons x dp => rfl
    | nil =>
      have hx := hs.resolve_right (by simp)
      cases hg : τ.γ <;> first | rfl | exact (hx hg).elim
  have hd := special_of_extended (descend_mem_extended ht.extended_empty τ.isDescent_descended)
  rw [h.regular] at hd
  rw [run_special h ht hs, ← ho]
  exact genuine ((descent_labels hl).2.2 h.descent) (ho.symm ▸ hd)

/-- The generated inputs satisfy the bounds above. A failed bound is counted as a
failure by the model. Only the safe branch occurs on the domain of the theorem. -/
def Pass (a : Item) : Prop := Safe a ∧ Accepted (run a)

def items (γ : RootType) (l : List Tuples) : List Item :=
  let pairs := l ×ˢ labels γ
  if PBP.IsB γ then pairs.filter (fun a ↦ decide (Accepted a)) else pairs

def testItems (dp : DualPart) (γ : RootType) : Option (List Item) :=
  (drcs dp γ).map (items γ)

theorem accepts_source {r : Record} (hr : r ∈ records dp γ) : Accepted (project r) := by
  obtain ⟨t,_,_,rfl⟩ := (mem_records ..).mp hr
  exact accepted t

theorem items_eq (dp : DualPart) (γ : RootType) :
    items γ (selected dp γ ∅) = (records dp γ).map project := by
  have he : (records dp γ).map project = selected dp γ ∅ ×ˢ labels γ := by
    simp [records,List.map_map,Function.comp_def,project_report]
  unfold items
  dsimp only
  rw [← he]
  split
  · apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact decide_eq_true (accepts_source hr)
  · rfl

theorem testItems_eq (h : OrbitInput dp γ) :
    testItems dp γ =
      if γ = .D ∧ dp = [] then none else some ((records dp γ).map project) := by
  rw [testItems,drcs_eq,h.regular]
  split
  · rfl
  · rw [Option.map_some,items_eq]

theorem record_correct (h : OrbitInput dp γ) (hs : γ ≠ .D ∨ dp ≠ [])
    {r : Record} (hr : r ∈ records dp γ) :
    Genuine dp (project r) ∧ Genuine dp.tail (run (project r)) ∧ Pass (project r) ∧
      ∃ τ, rowOf τ = r ∧ run (project r) = encode τ.descended ∧
        τ.IsDescent τ.descended := by
  obtain ⟨t,ho,ht,rfl⟩ := (mem_records ..).mp hr
  have h' := h.of_ordinary ho.symm
  have hs' : t.γ ≠ .D ∨ dp ≠ [] := by
    rcases hs with hs|hs
    · left
      intro hg
      rw [hg] at ho
      cases γ <;> simp_all [ordinary]
    · exact .inr hs
  have hu := genuine_output h' ht hs'
  exact ⟨genuine h' ht,hu,⟨safe _,hu.accepted⟩,t,rfl,run_special h' ht hs',
    t.isDescent_descended⟩

theorem items_success (h : OrbitInput dp γ) {l : List Item} (hl : testItems dp γ = some l)
    {a : Item} (ha : a ∈ l) :
    Genuine dp a ∧ Genuine dp.tail (run a) ∧ Pass a := by
  rw [testItems_eq h] at hl
  split at hl
  · contradiction
  · next hs =>
    obtain rfl := Option.some.inj hl
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi,ho,hp,_⟩ := record_correct h (not_and_or.mp hs) hr
    exact ⟨hi,ho,hp⟩

theorem items_nodup (h : OrbitInput dp γ) {l : List Item} (hl : testItems dp γ = some l) :
    l.Nodup := by
  rw [testItems_eq h] at hl
  split at hl
  · contradiction
  · obtain rfl := Option.some.inj hl
    rw [records,List.map_map]
    simpa [Function.comp_def,project_report] using
      (selected_nodup dp γ ∅).product (labels_nodup γ)

/-- A record is processed and passes exactly on the direct special list with all
of its permitted labels. Empty D fails before this list can be read. -/
theorem record_passes_iff (h : OrbitInput dp γ) (r : Record) :
    (∃ rs l, computeAllPBP dp γ = some rs ∧ r ∈ rs ∧ testItems dp γ = some l ∧
      project r ∈ l ∧ Pass (project r)) ↔
    (γ ≠ .D ∨ dp ≠ []) ∧
      ∃ τ, ordinary τ.γ = ordinary γ ∧ Special dp τ ∧ rowOf τ = r := by
  rw [computeAllPBP_eq h,testItems_eq h]
  split
  · next he => simp [he.1,he.2]
  · next he =>
    have hs := not_and_or.mp he
    constructor
    · rintro ⟨rs,l,h₁,hr,_⟩
      obtain rfl := Option.some.inj h₁
      exact ⟨hs,(mem_records ..).mp hr⟩
    · rintro ⟨_,hr⟩
      have hm := (mem_records dp γ r).mpr hr
      exact ⟨_,_,rfl,hm,rfl,List.mem_map_of_mem hm,(record_correct h hs hm).2.2.1⟩

/-- Increment one of the two counters at each iteration. -/
def step (n : ℕ × ℕ) (a : Item) : ℕ × ℕ :=
  if Pass a then (n.1+1,n.2) else (n.1,n.2+1)

def verifyDescent (dp : DualPart) (γ : RootType) : Option (ℕ × ℕ) :=
  (testItems dp γ).map fun l ↦ l.foldl step (0,0)

theorem loop (l : List Item) (hp : ∀ a ∈ l, Pass a) (p f : ℕ) :
    l.foldl step (p,f) = (p+l.length,f) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    have ha := hp a List.mem_cons_self
    rw [List.foldl_cons, step, ite_eq_left ha, ih (fun t ht ↦ hp t (List.mem_cons_of_mem _ ht)),
      List.length_cons]
    simp only [Prod.mk.injEq, and_true]
    omega

theorem labels_length (γ : RootType) :
    (labels γ).length = if PBP.IsB γ then 2 else 1 := by
  cases γ <;> simp [labels,PBP.IsB]

theorem verify_descent (h : OrbitInput dp γ) :
    verifyDescent dp γ = if γ = .D ∧ dp = [] then none
      else some (countPBP dp γ * (if PBP.IsB γ then 2 else 1),0) := by
  unfold verifyDescent
  rw [testItems_eq h]
  split
  · rfl
  · next hx =>
    have hl : testItems dp γ = some ((records dp γ).map project) := by
      rw [testItems_eq h,ite_eq_right hx]
    rw [Option.map_some, loop _ (fun _ ha ↦ (items_success h hl ha).2.2), List.length_map,
      length_records h, labels_length, Nat.zero_add]

theorem verify_descent_iff (h : OrbitInput dp γ) (p f : ℕ) :
    verifyDescent dp γ = some (p,f) ↔
      (γ ≠ .D ∨ dp ≠ []) ∧ p = countPBP dp γ * (if PBP.IsB γ then 2 else 1) ∧ f = 0 := by
  rw [verify_descent h]
  split
  · next he => simp [he.1,he.2]
  · next he => simp [not_and_or.mp he,eq_comm]

theorem verify_empty (h : OrbitInput [] γ) :
    verifyDescent [] γ = if γ = .D then none else some ((labels γ).length,0) := by
  have ha : countPBP [] γ = 1 := by
    cases γ with
    | C => have hh := h.length_C rfl; contradiction
    | _ => rfl
  simp [verify_descent h,ha,labels_length]

end BMSZ.Construction.LegacyDescentCheck
