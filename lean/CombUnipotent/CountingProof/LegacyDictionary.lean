import CombUnipotent.CountingProof.LegacyLookupCMList
import CombUnipotent.CountingProof.LegacyLookupBDList
import CombUnipotent.CountingProof.LegacyEnumeration

/-!
# Induction for the dictionary in standalone.build_pbp_bijection

Each shorter row list supplies the two possible next dictionaries.
The orthogonal one preserves the whole tail multiset. The symplectic
one preserves the label, signature and class after the next descent.
-/

noncomputable section
namespace DualPart.Counting.LegacyDictionary
open BMSZ.Counting.LegacyFill
open SignatureCounts

variable {xs : DualPart} {γ : RootType} {b : Bool} {x : ℕ} {w : PPSet}

structure Tables (xs : DualPart) (b : Bool) where
  orth : OrbitInput xs (bdLabel b) → ∀ {w}, w ∈ selections xs (bdLabel b) →
    (Paintings xs (bdLabel b) w ≃ Paintings xs (bdLabel b) ∅)
  symp : OrbitInput xs (cmLabel b) → ∀ {w}, w ∈ selections xs (cmLabel b) →
    (Paintings xs (cmLabel b) w ≃ Paintings xs (cmLabel b) ∅)
  outer : ∀ h {w} (hw : w ∈ selections xs (bdLabel b)),
    LegacyLookupCM.Preserves (orth h hw)
  inner : ∀ h {w} (hw : w ∈ selections xs (cmLabel b)),
    LegacyLookupBD.Preserves h hw (symp h hw)

theorem nil_choice (hw : w ∈ selections [] γ) : w = ∅ := by
  simpa [selections,primitivePairs,regular] using hw

def initial (b : Bool) : Tables [] b where
  orth _ _ hw := by
    obtain rfl := nil_choice hw
    exact Equiv.refl _
  symp _ _ hw := by
    obtain rfl := nil_choice hw
    exact Equiv.refl _
  outer _ _ hw := by
    obtain rfl := nil_choice hw
    exact fun _ ↦ ⟨rfl,List.Perm.refl _⟩
  inner _ _ hw := by
    obtain rfl := nil_choice hw
    exact fun _ ↦ ⟨rfl,rfl,rfl⟩

/-- Each orthogonal lookup is in the symplectic table on the shorter
list. Each symplectic lookup uses the opposite table after deleting bit 0. -/
def prepend (x : ℕ) (a : Tables xs b) : Tables (x :: xs) b where
  orth h _ hw :=
    LegacyLookupBD.step h hw (a.symp (bd_cm_orbit h) (bd_cm_selection h hw))
      (a.inner (bd_cm_orbit h) (bd_cm_selection h hw))
  symp h _ hw :=
    LegacyLookupCM.step h hw (a.orth (cm_orbit_tail h) (cm_selection h hw))
      (a.outer (cm_orbit_tail h) (cm_selection h hw))
  outer h _ hw :=
    LegacyLookupBD.step_preserves h hw _ (a.inner (bd_cm_orbit h) (bd_cm_selection h hw))
  inner h _ hw :=
    LegacyLookupCM.step_signature h hw _ (a.outer (cm_orbit_tail h) (cm_selection h hw))

def build (b : Bool) : (xs : DualPart) → Tables xs b
  | [] => initial b
  | x :: xs => prepend x (build b xs)

theorem orth_preserves (h : OrbitInput xs (bdLabel b)) (hw : w ∈ selections xs (bdLabel b)) :
    LegacyLookupCM.Preserves ((build b xs).orth h hw) :=
  (build b xs).outer h hw

theorem symp_preserves (h : OrbitInput xs (cmLabel b)) (hw : w ∈ selections xs (cmLabel b)) :
    LegacyLookupBD.Preserves h hw ((build b xs).symp h hw) :=
  (build b xs).inner h hw

theorem no_selection (xs : DualPart) (b : Bool) :
    (∀ (h : OrbitInput xs (bdLabel b)) (t : Paintings xs (bdLabel b) ∅),
      (build b xs).orth h (w := ∅) (by simp [selections]) t = t) ∧
    (∀ (h : OrbitInput xs (cmLabel b)) (t : Paintings xs (cmLabel b) ∅),
      (build b xs).symp h (w := ∅) (by simp [selections]) t = t) := by
  induction xs with
  | nil => exact ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  | cons x xs ih =>
    constructor
    · intro h t
      exact LegacyLookupBD.step_empty h _ ((build b xs).inner (bd_cm_orbit h)
        (w := ∅) (by simp [selections]))
        (fun a ↦ congrArg Subtype.val (ih.2 (bd_cm_orbit h) a)) t
    · intro h t
      exact LegacyLookupCM.step_empty h _ ((build b xs).outer (cm_orbit_tail h)
        (w := ∅) (by simp [selections]))
        (fun a ↦ congrArg Subtype.val (ih.1 (cm_orbit_tail h) a)) t

theorem orth_zero (h : OrbitInput xs (bdLabel b)) (hw : w ∈ selections xs (bdLabel b))
    (he : w = ∅) (t : Paintings xs (bdLabel b) w) :
    ((build b xs).orth h hw t).val = t.val := by
  subst w
  exact congrArg Subtype.val ((no_selection xs b).1 h t)

theorem symp_shortcut (h : OrbitInput (x :: xs) (cmLabel b))
    (hw : w ∈ selections (x :: xs) (cmLabel b)) (he : w.erase 0 = ∅)
    (t : Paintings (x :: xs) (cmLabel b) w) :
    ((build b (x :: xs)).symp h hw t).val = (undoCM h.parity hw t).val := by
  refine LegacyLookupCM.step_shortcut h hw _ (orth_preserves (cm_orbit_tail h)
    (cm_selection h hw)) he ?_ t
  have hz : w.descendCM = ∅ := by
    rw [← erase_descendCM w,he]
    rfl
  exact orth_zero (cm_orbit_tail h) (cm_selection h hw) hz

/-- Special-shape list used in both inverse lookup tables. -/
def targets (xs : DualPart) (γ : RootType) :=
  fill γ (shapes xs γ ∅).1 (shapes xs γ ∅).2

theorem targets_perm (xs : DualPart) (γ : RootType) :
    (targets xs γ).Perm (atSelection xs γ ∅) :=
  enumeration γ _ _

theorem orth_lookup (h : OrbitInput (x :: xs) (bdLabel b))
    (hw : w ∈ selections (x :: xs) (bdLabel b))
    (t : Paintings (x :: xs) (bdLabel b) w) :
    LegacyLookupBD.fetch b (targets (x :: xs) (bdLabel b))
      (LegacyLookupBD.request h hw
        ((build b xs).symp (bd_cm_orbit h) (bd_cm_selection h hw)) t) =
      some (((build b (x :: xs)).orth h hw t).val) :=
  LegacyLookupBD.fetch_step h hw _ (symp_preserves (bd_cm_orbit h) (bd_cm_selection h hw))
    (targets_perm _ _) t

theorem symp_lookup (h : OrbitInput (x :: xs) (cmLabel b))
    (hw : w ∈ selections (x :: xs) (cmLabel b))
    (t : Paintings (x :: xs) (cmLabel b) w) :
    LegacyLookupCM.fetch (targets (x :: xs) (cmLabel b))
      (LegacyLookupCM.request h hw
        ((build b xs).orth (cm_orbit_tail h) (cm_selection h hw)) t) =
      some (((build b (x :: xs)).symp h hw t).val) :=
  LegacyLookupCM.fetch_step h hw _ (orth_preserves (cm_orbit_tail h) (cm_selection h hw))
    (targets_perm _ _) t

/-- The exterior B sign is restored after consulting the single B table. -/
def convert {γ : RootType} (h : OrbitInput xs γ) (hw : w ∈ selections xs γ) :
    Paintings xs γ w ≃ Paintings xs γ ∅ := by
  cases γ with
  | Bplus => exact (build true xs).orth h hw
  | Bminus =>
    exact LegacyLookupCM.signedChange ((build true xs).orth (h.of_ordinary rfl) hw) .Bminus rfl
  | D => exact (build false xs).orth h hw
  | C => exact (build false xs).symp h hw
  | M => exact (build true xs).symp h hw

theorem convert_signature (h : OrbitInput xs γ) (hw : w ∈ selections xs γ)
    (t : Paintings xs γ w) : (convert h hw t).val.signature = t.val.signature := by
  cases γ with
  | Bplus => exact (orth_preserves (b := true) h hw t).1
  | Bminus =>
    exact (LegacyLookupCM.signedChange_preserves (γ := .Bminus)
      (orth_preserves (b := true) (h.of_ordinary rfl) hw) rfl t).1
  | D => exact (orth_preserves (b := false) h hw t).1
  | C =>
    exact (signature_CM (.inl rfl) h.parity (by simp [selections]) (convert h hw t)).trans
      (signature_CM (.inl rfl) h.parity hw t).symm
  | M =>
    exact (signature_CM (.inr rfl) h.parity (by simp [selections]) (convert h hw t)).trans
      (signature_CM (.inr rfl) h.parity hw t).symm

theorem convert_empty (h : OrbitInput xs γ) (t : Paintings xs γ ∅) :
    convert h (w := ∅) (by simp [selections]) t = t := by
  cases γ with
  | Bplus => exact (no_selection xs true).1 h t
  | Bminus =>
    have hp : OrbitInput xs .Bplus := h.of_ordinary rfl
    let u := LegacyLookupCM.untag (γ := .Bminus) (b := true) xs ∅ rfl
    exact (congrArg u.symm ((no_selection xs true).1 hp (u t))).trans (u.symm_apply_apply t)
  | D => exact (no_selection xs false).1 h t
  | C => exact (no_selection xs false).2 h t
  | M => exact (no_selection xs true).2 h t

def bijection (h : OrbitInput xs γ) : Family xs γ ≃ Extended xs γ where
  toFun t := (convert h t.1.prop t.2,t.1)
  invFun t := ⟨t.2,(convert h t.2.prop).symm t.1⟩
  left_inv := by rintro ⟨w,t⟩; simp
  right_inv := by rintro ⟨t,w⟩; simp

theorem retains (h : OrbitInput xs γ) (t : Family xs γ) :
    (bijection h t).2 = t.1 ∧ (bijection h t).1.val.signature = t.2.val.signature :=
  ⟨rfl, convert_signature h t.1.prop t.2⟩

def fixed (h : OrbitInput xs γ) (z : BMSZ.Orbit.Signs) :
    {t : Family xs γ // t.2.val.signature = z} ≃
      {t : Extended xs γ // t.1.val.signature = z} :=
  (bijection h).subtypeEquiv fun t ↦ by rw [(retains h t).2]

end DualPart.Counting.LegacyDictionary
