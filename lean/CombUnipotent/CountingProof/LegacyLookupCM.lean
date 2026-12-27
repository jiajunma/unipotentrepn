import CombUnipotent.CountingProof.BDErase
import CombUnipotent.CountingProof.SelectedSymbol
import CombUnipotent.CountingProof.SignatureSupportB

/-!
# The C and M inverse-descent dictionary in standalone.build_pbp_bijection

The lower dictionary is keyed by the two painted diagrams. A type B
call uses Bplus on both sides. The tag saved before that call is
restored before the inverse descent lookup.
-/

noncomputable section
namespace DualPart.Counting.LegacyLookupCM
open SignatureCounts BMSZ.Orbit

variable {dp : DualPart} {x : ℕ} {b : Bool} {w v : PPSet} {γ : RootType}

def lowerC (a : DRCSymbol) : DRCSymbol := if a = .c then .s else a

/-- The extra boundary letter is the only possible c in a selected B tail. -/
theorem flip_tail (t : Paintings dp .Bplus w) :
    ((flipB dp w) t).val.selectedTail = t.val.selectedTail.map lowerC := by
  have hn (i : ℕ) : t.val.Q.paint i 0 ≠ .c := by
    intro hc
    have ha := t.val.sym_Q i 0 (t.val.Q.cell_of_ne_dot (by decide : DRCSymbol.c ≠ .dot) hc)
    simp [t.property.1,hc,DRCSymbol.allowed] at ha
  have hs (m : ℕ) : (PBP.slice t.val.Q m).map lowerC = PBP.slice t.val.Q m := by
    simp [PBP.slice,List.map_map,Function.comp_def,lowerC,hn]
  let u := flipB dp w t
  have he : u.val.extraBAt t.val.cutB = lowerC (t.val.extraBAt t.val.cutB) := by
    simp only [PBP.extraBAt,u.property.1,t.property.1,
      show u.val.Q = t.val.Q from rfl]
    split_ifs <;> simp [lowerC,hn] at *
  change u.val.selectedTail = _
  simp only [PBP.selectedTail,u.property.1,t.property.1,
    show u.val.cutB = t.val.cutB from rfl,show u.val.Q = t.val.Q from rfl,
    List.map_cons,hs,he]

theorem flip_preserves {t : Paintings dp .Bplus w} {s : Paintings dp .Bplus v}
    (hs : s.val.signature = t.val.signature) (hp : s.val.selectedTail.Perm t.val.selectedTail) :
    ((flipB dp v) s).val.signature = ((flipB dp w) t).val.signature ∧
    ((flipB dp v) s).val.selectedTail.Perm ((flipB dp w) t).val.selectedTail := by
  refine ⟨?_,by rw [flip_tail,flip_tail]; exact hp.map _⟩
  have h := flipB_signature s
  rw [hs,flipB_signature t,Prod.mk.injEq] at h
  exact Prod.ext (Nat.add_left_cancel h.1).symm h.2.symm

theorem class_perm {u z : List DRCSymbol} (hp : u.Perm z) : wordClass u = wordClass z := by
  by_cases hu : u = []
  · subst u
    rw [← hp.nil_eq]
  have hz : z ≠ [] := by rintro rfl; exact hu hp.symm.nil_eq.symm
  have hs (k : ℕ) : SignatureCounts.Small u k ↔ SignatureCounts.Small z k := by simp only [SignatureCounts.Small,hp.mem_iff]
  exact class_eq hu hz (hs 1) (hs 3)

/-- Normalize to the unsigned dictionary's representative (Bplus in type B). -/
def untag (dp : DualPart) (w : PPSet) (ho : ordinary γ = ordinary (bdLabel b)) :
    Paintings dp γ w ≃ Paintings dp (bdLabel b) w := by
  cases b <;> cases γ <;> simp [ordinary,bdLabel] at ho
  · exact Equiv.refl _
  · exact Equiv.refl _
  · exact (flipB dp w).symm

theorem untag_cells (ho : ordinary γ = ordinary (bdLabel b)) (a : Paintings dp γ w) :
    (untag dp w ho a).val.P = a.val.P ∧ (untag dp w ho a).val.Q = a.val.Q := by
  cases b <;> cases γ <;> try exact ⟨rfl,rfl⟩
  all_goals contradiction

def signedChange (e : Paintings dp (bdLabel b) w ≃ Paintings dp (bdLabel b) v) :
    BD.Change dp b w v :=
  fun _ ho ↦ (untag dp w ho).trans (e.trans (untag dp v ho).symm)

def tagged (e : Paintings dp (bdLabel b) w ≃ Paintings dp (bdLabel b) v) :
    BD dp b w ≃ BD dp b v := BD.change (signedChange e)

def raw (a : BD dp b w) : Paintings dp (bdLabel b) w :=
  untag dp w a.ordinary_eq a.paint

theorem raw_cells (a : BD dp b w) :
    (raw a).val.P = a.val.P ∧ (raw a).val.Q = a.val.Q :=
  untag_cells a.ordinary_eq a.paint

theorem tagged_cells (e : Paintings dp (bdLabel b) w ≃ Paintings dp (bdLabel b) v)
    (a : BD dp b w) :
    (tagged e a).val.γ = a.val.γ ∧ (tagged e a).val.P = (e (raw a)).val.P ∧
      (tagged e a).val.Q = (e (raw a)).val.Q := by
  let z := signedChange e _ a.ordinary_eq a.paint
  have hz : untag dp v a.ordinary_eq z = e (raw a) :=
    Equiv.apply_symm_apply _ _
  have hc := untag_cells a.ordinary_eq z
  rw [hz] at hc
  exact ⟨z.property.1,hc.1.symm,hc.2.symm⟩

/-- Recursive invariant on the untagged dictionary. -/
def Preserves (e : Paintings dp (bdLabel b) w ≃ Paintings dp (bdLabel b) v) : Prop :=
  ∀ t, (e t).val.signature = t.val.signature ∧
    (e t).val.selectedTail.Perm t.val.selectedTail

theorem signedChange_preserves {e : Paintings dp (bdLabel b) w ≃ Paintings dp (bdLabel b) v}
    (he : Preserves e) (ho : ordinary γ = ordinary (bdLabel b)) (a : Paintings dp γ w) :
    let z := signedChange e γ ho a
    z.val.signature = a.val.signature ∧ z.val.selectedTail.Perm a.val.selectedTail := by
  cases b <;> cases γ <;> simp [ordinary,bdLabel] at ho
  · exact he a
  · exact he a
  · let t := (flipB dp w).symm a
    have hs := flip_preserves (he t).1 (he t).2
    rw [show flipB dp w t = a from Equiv.apply_symm_apply _ _] at hs
    exact hs

theorem tagged_preserves {e : Paintings dp (bdLabel b) w ≃ Paintings dp (bdLabel b) v}
    (he : Preserves e) (a : BD dp b w) :
    (tagged e a).val.γ = a.val.γ ∧ (tagged e a).val.signature = a.val.signature ∧
      tailClass (tagged e a).val = tailClass a.val := by
  have hs := signedChange_preserves he a.ordinary_eq a.paint
  refine ⟨(tagged_cells e a).1,hs.1,?_⟩
  rw [class_eq_selected (tagged e a).property,class_eq_selected a.property]
  exact class_perm hs.2

/-- The exact domain of keys, including the equal-row restriction of 10.8. -/
abbrev Keys (x : ℕ) (dp : DualPart) (b : Bool) (v : PPSet) :=
  {u : BD dp b v // x = first dp → tailClass u.val ≠ .SS}

def descend (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b))
    (t : Paintings (x :: dp) (cmLabel b) w) : BD dp b w.descendCM :=
  ⟨cmDescend h.parity hw t,(cmDescend_mem h hw t).1⟩

def lookup (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) :
    Paintings (x :: dp) (cmLabel b) w ≃ Keys x dp b w.descendCM :=
  Equiv.ofBijective (fun t ↦ ⟨descend h hw t,(cmDescend_mem h hw t).2⟩) (by
    constructor
    · intro t u he
      exact cmDescend_injective h.parity hw
        (congrArg (fun z : Keys x dp b w.descendCM ↦ z.val.val) he)
    · intro z
      obtain ⟨t,ht⟩ := (cmDescend_image h hw).mpr
        (mem_cmTargets.mpr ⟨z.val.property,z.property⟩)
      exact ⟨t,Subtype.ext (Subtype.ext ht)⟩)

/-- The two diagrams and saved target tag together give a faithful key. -/
def key (τ : PBP) := ((τ.P,τ.Q),τ.γ)

theorem key_injective : Function.Injective key := by
  intro a b he
  simp only [key,Prod.mk.injEq] at he
  exact PBP.ext'' he.2 he.1.1 he.1.2

theorem special_injective (dp : DualPart) (b : Bool) :
    Function.Injective (fun t : Paintings dp (cmLabel b) ∅ ↦ key t.val.descended) :=
  key_injective.comp (cm_inj (cmLabel b) (by cases b <;> simp [cmLabel]))

/-- The inverse table has exactly one entry at a supplied key precisely
when the ordinary descent-image test passes. -/
theorem special_iff (h : OrbitInput (x :: dp) (cmLabel b)) (ρ : PBP) :
    (∃! t : Paintings (x :: dp) (cmLabel b) ∅, key t.val.descended = key ρ) ↔
      ρ ∈ bdList dp b ∅ ∧ (x = first dp → tailClass ρ ≠ .SS) := by
  have h₀ : (∅ : PPSet) ∈ selections (x :: dp) (cmLabel b) := by simp [selections]
  have hz : PPSet.descendCM ∅ = ∅ := by ext; simp [PPSet.mem_descendCM]
  have hs := prop_10_8 (ρ := ρ) h h₀
  simp only [cmDescend_of_absent h.parity h₀ (by simp),hz,← symbol_not_s] at hs
  simp only [key_injective.eq_iff]
  exact hs

def transport (x : ℕ) (e : Paintings dp (bdLabel b) w ≃ Paintings dp (bdLabel b) v)
    (he : Preserves e) : Keys x dp b w ≃ Keys x dp b v :=
  (tagged e).subtypeEquiv fun a ↦ by rw [(tagged_preserves he a).2.2]

def step (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b))
    (e : Paintings dp (bdLabel b) w.descendCM ≃ Paintings dp (bdLabel b) ∅)
    (he : Preserves e) : Paintings (x :: dp) (cmLabel b) w ≃ Paintings (x :: dp) (cmLabel b) ∅ :=
  (lookup h hw).trans ((transport x e he).trans
    (lookup h (w := ∅) (by simp [selections])).symm)

variable (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b))
    (e : Paintings dp (bdLabel b) w.descendCM ≃ Paintings dp (bdLabel b) ∅)
    (he : Preserves e)

theorem step_eq (t : Paintings (x :: dp) (cmLabel b) w) :
    cmDescend h.parity (w := ∅) (by simp [selections]) (step h hw e he t) =
      (tagged e (descend h hw t)).val := by
  have hz : (∅ : PPSet) ∈ selections (x :: dp) (cmLabel b) := by simp [selections]
  have hk := (lookup h hz).apply_symm_apply (transport x e he (lookup h hw t))
  exact congrArg (fun u : Keys x dp b ∅ ↦ u.val.val) hk

theorem step_signature (t : Paintings (x :: dp) (cmLabel b) w) :
    let a := cmDescend h.parity hw t
    let z := cmDescend h.parity (w := ∅) (by simp [selections]) (step h hw e he t)
    z.γ = a.γ ∧ z.signature = a.signature ∧ tailClass z = tailClass a := by
  dsimp only
  rw [step_eq]
  exact tagged_preserves he (descend h hw t)

/-- The key requested after recursively pairing the two diagrams without a tag. -/
def request (t : Paintings (x :: dp) (cmLabel b) w) :=
  let u := e (raw (descend h hw t))
  ((u.val.P,u.val.Q), (cmDescend h.parity hw t).γ)

theorem step_key (t : Paintings (x :: dp) (cmLabel b) w) :
    key (step h hw e he t).val.descended = request h hw e t := by
  have ha := tagged_cells e (descend h hw t)
  have hz : (∅ : PPSet) ∈ selections (x :: dp) (cmLabel b) := by simp [selections]
  rw [← cmDescend_of_absent h.parity hz (by simp),step_eq]
  exact Prod.ext (Prod.ext ha.2.1 ha.2.2) ha.1

include he in
theorem unique_hit (t : Paintings (x :: dp) (cmLabel b) w) :
    ∃! s : Paintings (x :: dp) (cmLabel b) ∅, key s.val.descended = request h hw e t :=
  ⟨step h hw e he t,step_key h hw e he t,fun _ hs ↦
    special_injective _ _ (hs.trans (step_key h hw e he t).symm)⟩

/-- The recursive step also describes the early return after removing
the sole selected pair, and the pre-filled empty-selection table. -/
theorem step_shortcut (hw₀ : w.erase 0 = ∅)
    (he₀ : ∀ a, (e a).val = a.val) (t : Paintings (x :: dp) (cmLabel b) w) :
    (step h hw e he t).val = (undoCM h.parity hw t).val := by
  let u := undoCM h.parity hw t
  let a : Paintings (x :: dp) (cmLabel b) ∅ :=
    ⟨u.val,by rw [← hw₀]; exact u.property⟩
  suffices step h hw e he t = a from congrArg Subtype.val this
  apply special_injective
  change key (step h hw e he t).val.descended = key u.val.descended
  rw [step_key,request]
  simp only [he₀]
  have hr := raw_cells (descend h hw t)
  exact Prod.ext (Prod.ext hr.1 hr.2) rfl

/-- Normalization forgets exactly the label. -/
theorem raw_eq_iff (u v : BD dp b w) :
    raw u = raw v ↔ u.val.P = v.val.P ∧ u.val.Q = v.val.Q := by
  have hu := raw_cells u
  have hv := raw_cells v
  constructor
  · intro h
    rw [← hu.1,← hu.2,← hv.1,← hv.2,h]
    exact ⟨rfl,rfl⟩
  · rintro ⟨hp,hq⟩
    exact Subtype.ext (PBP.ext'' ((raw u).property.1.trans (raw v).property.1.symm)
      (hu.1.trans (hp.trans hv.1.symm)) (hu.2.trans (hq.trans hv.2.symm)))

theorem request_eq (t : Paintings (x :: dp) (cmLabel b) w) :
    request h hw e t = key (tagged e (descend h hw t)).val := by
  have ha := tagged_cells e (descend h hw t)
  exact (Prod.ext (Prod.ext ha.2.1 ha.2.2) ha.1).symm

/-- Sharp lookup criterion for a lower bijection, without the recursive invariant. -/
theorem hit_iff (t : Paintings (x :: dp) (cmLabel b) w) :
    (∃! s : Paintings (x :: dp) (cmLabel b) ∅, key s.val.descended = request h hw e t) ↔
      (x = first dp → tailClass (tagged e (descend h hw t)).val ≠ .SS) := by
  rw [request_eq,special_iff h,and_iff_right (tagged e (descend h hw t)).property]

theorem all_hit_iff :
    (∀ t, ∃! s : Paintings (x :: dp) (cmLabel b) ∅, key s.val.descended = request h hw e t) ↔
      (x = first dp → ∀ u : BD dp b w.descendCM,
        tailClass u.val ≠ .SS → tailClass (tagged e u).val ≠ .SS) := by
  simp only [hit_iff]
  constructor
  · intro ha hx u hu
    obtain ⟨t,ht⟩ := (lookup h hw).surjective ⟨u,fun _ ↦ hu⟩
    have he' : descend h hw t = u := congrArg Subtype.val ht
    rw [← he']
    exact ha t hx
  · exact fun ha t hx ↦ ha hx _ ((cmDescend_mem h hw t).2 hx)

/-- Identity of the pre-filled table when the recursive empty selection is fixed. -/
theorem step_empty
    (e₀ : Paintings dp (bdLabel b) (PPSet.descendCM ∅) ≃ Paintings dp (bdLabel b) ∅)
    (hp : Preserves e₀) (hi : ∀ a, (e₀ a).val = a.val)
    (t : Paintings (x :: dp) (cmLabel b) ∅) :
    step h (by simp [selections]) e₀ hp t = t := by
  have hz : (∅ : PPSet) ∈ selections (x :: dp) (cmLabel b) := by simp [selections]
  exact Subtype.ext ((step_shortcut h hz e₀ hp (by simp) hi t).trans
    (undoCM_of_absent h.parity hz (by simp) t))

end DualPart.Counting.LegacyLookupCM
