import CombUnipotent.Symmetric.MarkedLinearParameter

/-! # The conjugacy quotient of the linear matrix parameters -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard Roots

variable {n p : ℕ} {q : Bool} {W : Type*} [AddCommGroup W] [Module ℂ W]

def linearRange (q : Bool) : Marked n → Prop :=
  if q then perfect else unrestricted

theorem linearRange_iff (x : Marked n) : linearRange q x ↔ (q = true → x.perfect) := by
  cases q <;> simp [linearRange, unrestricted]

theorem move_perfect {x y : Marked n} {g : S n} (h : g • x = y) :
    x.perfect ↔ y.perfect := by
  constructor
  · intro hp i hi
    obtain ⟨j, rfl⟩ := g.surjective i
    exact hp j ((x.fixed_iff y h j).mp hi)
  · exact fun hp i hi ↦ hp (g i) ((x.fixed_iff y h i).mpr hi)

variable {X : LinearData q W} {κ : Prop} {w : Fin n → ℤ}

theorem LinearParameter.mem_range (P : LinearParameter X κ w) : linearRange q P.tag := by
  rw [linearRange_iff]
  rintro rfl
  rw [P.tag_eq, quaternionic_tag P.frame.perfect]
  exact (move_perfect (x := P.x) (g := P.family.1) rfl).mp P.frame.perfect

theorem LinearParameter.range_iff [FiniteDimensional ℂ W] (X : LinearData q W) (κ : Prop)
    (hn : finrank ℂ W = n) (hw : Coset p w) (x : Marked n) :
    (∃ P : LinearParameter X κ w, P.tag = x) ↔ linearRange q x := by
  constructor
  · rintro ⟨P, rfl⟩
    exact P.mem_range
  · intro hx
    obtain ⟨B, h⟩ := (linear_frame_iff x X).mpr ⟨hn, (linearRange_iff x).mp hx⟩
    let e := x.linearLabels (fun _ _ ↦ κ) hw 1
    let y : {y : Marked n // y.partner = x.partner} := ⟨x, rfl⟩
    refine ⟨⟨x, B, h, 1, e.symm y⟩, ?_⟩
    change (1 : S n) • (e (e.symm y)).val = x
    rw [e.apply_symm_apply, one_smul]

def LinearParameter.conjugacy (X : LinearData q W) (κ : Prop) (w : Fin n → ℤ) :
    Setoid (LinearParameter X κ w) :=
  parameterSetoid (fun P Q ↦ P.triple.Conjugate Q.triple) LinearParameter.tag
    LinearParameter.conjugate_iff

abbrev LinearParameter.Classes (X : LinearData q W) (κ : Prop) (w : Fin n → ℤ) :=
  Quotient (LinearParameter.conjugacy X κ w)

def LinearParameter.quotientEquiv [FiniteDimensional ℂ W] (X : LinearData q W) (κ : Prop)
    (hn : finrank ℂ W = n) (hw : Coset p w) :
    LinearParameter.Classes X κ w ≃ {x : Marked n // linearRange q x} :=
  classEquiv _ _ LinearParameter.conjugate_iff _ (LinearParameter.range_iff X κ hn hw)

theorem LinearParameter.quotientEquiv_mk [FiniteDimensional ℂ W]
    (hn : finrank ℂ W = n) (hw : Coset p w) (P : LinearParameter X κ w) :
    (LinearParameter.quotientEquiv X κ hn hw (Quotient.mk _ P)).val = P.tag := rfl

end BMSZ.Counting.Symmetric.Marked
