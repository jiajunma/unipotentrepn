import CombUnipotent.Symmetric.MarkedCrossGenuine

/-! # The permutation action on numbered families with their orderings -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Roots

variable {n p : ℕ}

/-- Assemble transport between orderings into a left action on the total space. -/
@[instance_reducible] def orderAction (F : S n → Type) (f : ∀ {a} (b : S n), F a → F b)
    (hid : ∀ a (v : F a), f a v = v)
    (hcomp : ∀ a b c (v : F a), f c (f b v) = f c v) : MulAction (S n) (Σ a, F a) where
  smul g v := ⟨g * v.1, f (g * v.1) v.2⟩
  one_smul := by
    rintro ⟨a, v⟩
    change @Sigma.mk _ F (1 * a) (f (1 * a) v) = _
    exact (congrArg (fun b ↦ @Sigma.mk _ F b (f b v)) (one_mul a)).trans
      (congrArg (@Sigma.mk _ F a) (hid a v))
  mul_smul g h := by
    rintro ⟨a, v⟩
    change @Sigma.mk _ F ((g * h) * a) (f ((g * h) * a) v) =
      @Sigma.mk _ F (g * (h * a)) (f (g * (h * a)) (f (h * a) v))
    exact (congrArg (fun b ↦ @Sigma.mk _ F b (f b v)) (mul_assoc g h a)).trans
      (congrArg (@Sigma.mk _ F _) (hcomp _ _ _ v).symm)

variable (x : Marked n) (u : Bool) (C : Fin n → Fin n → Prop) (w : Fin n → ℤ)

abbrev Numbered := Σ a, x.Ordinary u (x.baseWeight u C w a)

abbrev Covered := Σ a, x.Genuine (x.baseWeight true C w a)

variable {w}

@[instance_reducible] def ordinaryAction (hw : Coset p w) : MulAction (S n) (x.Numbered u C w) :=
  orderAction (fun a ↦ x.Ordinary u (x.baseWeight u C w a))
    (fun b γ ↦ Ordinary.cross hw b γ) (fun _ γ ↦ γ.cross_self hw)
    (fun _ b c γ ↦ γ.cross_mul hw b c)

@[instance_reducible] def coveredAction (hw : Coset p w) : MulAction (S n) (x.Covered C w) :=
  orderAction (fun a ↦ x.Genuine (x.baseWeight true C w a))
    (fun b γ ↦ Genuine.cross hw b γ) (fun _ γ ↦ γ.cross_self hw)
    (fun _ b c γ ↦ γ.cross_mul hw b c)

theorem ordinary_smul (hw : Coset p w) (g : S n) (γ : x.Numbered u C w) :
    let := x.ordinaryAction u C hw
    g • γ = ⟨g * γ.1, Ordinary.cross hw (g * γ.1) γ.2⟩ := rfl

theorem covered_smul (hw : Coset p w) (g : S n) (γ : x.Covered C w) :
    let := x.coveredAction C hw
    g • γ = ⟨g * γ.1, Genuine.cross hw (g * γ.1) γ.2⟩ := rfl

end BMSZ.Counting.Symmetric.Marked
