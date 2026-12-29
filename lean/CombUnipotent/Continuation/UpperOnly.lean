import CombUnipotent.Continuation.ClassicalCount

/-!
# A one-sided route from the weighted bound to classical counting

For an upper bound a label passing the geometric cutoff only has to map
into the finite cell. No converse or surjectivity on labels is required.
The individual Cartan bounds are used just at the active labels.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.Catalogue
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl JInduction
open scoped Classical TensorProduct
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source

variable {G H L : Type} [Group G] [Group H] [Finite G] [Finite H] [Fintype L]
  {xs : DualPart} {s : Kind} {i : Branch} {h : DualOrbit xs (root s)}
  {S : Resolution G L} {A : L → Prop} {φ : H →* G} (T : Catalogue S φ h i)

/-- The forward direction of the orbit test puts the active label on the selected branch. -/
theorem in_cell (ht : T.testsOn A) {l : L} (hl : Active S A φ l) :
    T.code l ∈ DirectSupport h i := by
  obtain ⟨p,q,a,b,hp,hq,he⟩ := T.fromLabel l
  have hu := T.weight_le l a b hp hq he (ht l p q a b he hl)
  have hj := joint_one h (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hl.2) hu))
  have hw := T.weight_eq l a b he hj
  split at hw
  · next hx => exact ⟨p,q,hj,joint_branches h i hj,hx.symm⟩
  · exact (hl.2 hw).elim

def intoCell (ht : T.testsOn A) : {l // Active S A φ l} ↪ DirectSupport h i where
  toFun l := ⟨T.code l.val,T.in_cell ht l.prop⟩
  inj' _ _ he := Subtype.ext (T.inj (congrArg Subtype.val he))

/-- A bound on individual Cartan multiplicities, for one summand at a time. -/
def cartanBound (A : L → Prop) (m : L → ℕ) (z : Signs) : Prop :=
  ∀ l, Active S A φ l → ∀ u, T.code l = parameter h i u →
    m l ≤ Nat.card (CellSum.summand h i z u)

variable {z : Signs}

theorem cell_bound (ht : T.testsOn A) {m : L → ℕ} (hc : T.cartanBound A m z)
    (l : {l // Active S A φ l}) :
    m l.val ≤ CellSum.mult h i z (T.intoCell ht l) := by
  obtain ⟨u,hu⟩ := (direct_parameter h i _).mp (T.in_cell ht l.prop)
  have he : T.intoCell ht l = directCell h i (Quotient.mk _ u) :=
    Subtype.ext (by rw [directCell_apply]; exact hu.symm)
  rw [he,CellSum.mult_selected]
  exact hc l.val l.prop u hu.symm

/-- A sum over a subset suffices for the desired upper bound on every signature. -/
theorem weighted_bound (ht : T.testsOn A) {m : L → ℕ} (hc : T.cartanBound A m z) :
    (∑ l with A l, m l * weight S φ l) ≤ Nat.card (Coherent h z i) := by
  let := Fintype.ofFinite {l // Active S A φ l}
  let := Fintype.ofFinite (DirectSupport h i)
  rw [weighted_split,T.zero_loss ht,add_zero,← count_spec h,← CellSum.sum_eq]
  calc
    _ ≤ ∑ l, CellSum.mult h i z (T.intoCell ht l) := sum_le_sum fun l _ ↦ T.cell_bound ht hc l
    _ = ∑ v ∈ univ.image (T.intoCell ht), CellSum.mult h i z v :=
      (sum_image (T.intoCell ht).injective.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

variable {C V X B U W : Type} [Fintype C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ X]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G X}
  (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)

omit [FiniteDimensional ℂ V] in
theorem bound_of_cartan (A : L → Prop) (hc : T.CartanAt ρ z) :
    T.cartanBound A (S.mult ρ) z :=
  fun l _ u he ↦ (hc l u he).le

include D e

/-- The inequality in Corollary 8.7 without the converse cutoff or cell compatibility. -/
theorem weak_8_7 (ht : T.testsOn A) (hc : T.cartanBound A (S.mult ρ) z) :
    Nat.card U ≤ Nat.card (Coherent h z i) :=
  (thm_5_3_le D e).trans (T.weighted_bound ht hc)

theorem weak_2_27 (ht : T.testsOn A) (hc : T.cartanBound A (S.mult ρ) z)
    (hg : OrbitInput xs (root s)) :
    Nat.card U ≤ decorations xs s * Nat.card (SpecialAt xs s z) :=
  (ClassicalLabels.bound_iff h hg z i _).mpr (T.weak_8_7 D e ht hc)

theorem weak_empty [Finite U] (ht : T.testsOn A) (hc : T.cartanBound A (S.mult ρ) z)
    (hn : ¬ Relevant xs s z i) : IsEmpty U := by
  apply thm_2_20_empty h hn
  apply le_antisymm (T.weak_8_7 D e ht hc)
  simp [Coherent,hn]

/-- The requisite lower bound on the good packet can come from Construction. -/
theorem weak_2_20 [Finite U] {Y R : Type*} [Finite Y] [Finite R]
    (ht : T.testsOn A) (hc : T.cartanBound A (S.mult ρ) z)
    (hr : Relevant xs s z i) (ind : Y × R → U) (hi : Function.Injective ind)
    (gl : Nat.card (Bad.PAP (badDiagram h) s) ≤ Nat.card Y)
    (residual : Nat.card (GoodIndex xs s z) ≤ Nat.card R) :
    Function.Bijective ind := by
  apply TypeA.complete hi
  apply le_antisymm (Nat.card_le_card_of_injective ind hi)
  have hu := T.weak_8_7 D e ht hc
  rw [Nat.card_congr (leviEquiv h hr), Nat.card_prod] at hu
  rw [Nat.card_prod]
  exact hu.trans (Nat.mul_le_mul gl residual)

end BMSZ.Counting.Continuation.Catalogue
