import CombUnipotent.Symmetric.MarkedWeightMap

/-! # Definition 4.2 on the ordinary tori of type A -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv Wreath.TypeD RealTorus
open scoped Classical

variable {n t s r : ℕ} {A : Type} [Fintype A] {x : Marked n} {u : Bool}

namespace Layout
variable (e : x.Layout u t s r A) (w : Fin n → ℤ)

/-- Families on the full integral translation lattice, with prescribed
doubled base differential in numbered coordinates. -/
abbrev Families := Gamma e.weight.toAddMonoidHom (e.weight w)

theorem family_iff : Nonempty (e.Families w) ↔ x.circleTest u w :=
  (Gamma.nonempty _ _).trans (e.periodic_iff w)

def familyEquiv (h : x.circleTest u w) : e.Families w ≃ (A → Bool) :=
  (Gamma.components _ ((e.periodic_iff w).mpr h)).trans (signEquiv A).symm

theorem restriction (h : x.circleTest u w) (γ : e.Families w) :
    signChar (e.familyEquiv w h γ) = (γ.atWeight 0).comp (signs t s r) :=
  (signEquiv A).apply_symm_apply γ.split

theorem mark_test (h : x.circleTest u w) (γ : e.Families w) (i : A) :
    γ.atWeight 0 (signs t s r (Pi.mulSingle i (-1))) =
      if e.familyEquiv w h γ i then -1 else 1 := by
  change ((γ.atWeight 0).comp (signs t s r)) _ = _
  rw [← e.restriction w h γ, signChar_test]

theorem family_card (h : x.circleTest u w) :
    Nat.card (e.Families w) = 2 ^ Fintype.card A := by
  rw [Nat.card_congr (e.familyEquiv w h), Nat.card_eq_fintype_card]
  simp

theorem unique_of_empty [IsEmpty A] (h : x.circleTest u w) : Nonempty (Unique (e.Families w)) :=
  ⟨(e.familyEquiv w h).unique⟩

theorem shifted_iff (cv : Bool) (o : S n) (C : Fin n → Fin n → Prop) :
    Nonempty (e.Families (x.shifted u cv o C w)) ↔ x.compatible u cv w :=
  (e.family_iff _).trans (x.period_test_iff _ _ _ _ _)

end Layout

variable (x : Marked n) (o : S n) (C : Fin n → Fin n → Prop)
  (w : Fin n → ℤ) {p : ℕ}

theorem real_card (h : Roots.Coset p w) :
    Nat.card (x.linearLayout.Families (x.shifted false false o C w)) =
      2 ^ (x.profile.c + x.profile.d) := by
  rw [x.linearLayout.family_card _ (x.linear_test o C w h)]
  simp [Singles]

theorem perfect.unique_linear (hp : x.perfect) (h : Roots.Coset p w) :
    Nonempty (Unique (x.linearLayout.Families (x.shifted false false o C w))) := by
  have he : Fintype.card x.Singles = 0 := by
    have hc : x.profile.c = 0 := hp.no_solo false
    simp [Singles, hc, x.profile_d, hp.no_solo]
  let : IsEmpty x.Singles := Fintype.card_eq_zero_iff.mp he
  exact x.linearLayout.unique_of_empty _ (x.linear_test o C w h)

theorem unitary_unique_iff (cv : Bool) (h : Roots.Coset p w) :
    Nonempty (Unique (x.unitaryLayout.Families (x.shifted true cv o C w))) ↔
      p ≠ Roots.goodBit n (TypeA.unitaryLabel cv) ∨ x.perfect := by
  rw [← x.unitary_test cv o C w h]
  exact ⟨fun ⟨a⟩ ↦ (x.unitaryLayout.family_iff _).mp ⟨a.default⟩,
    x.unitaryLayout.unique_of_empty _⟩

end BMSZ.Counting.Symmetric.Marked
