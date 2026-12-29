import CombUnipotent.Continuation.Equation
import CombUnipotent.Continuation.SupportWeight
import CombUnipotent.CountingProof.ClassicalLabels

/-!
# JEMS §§7–9 from the weighted Theorem 5.3 for the six classical types

Here the input is the diagram of a dual orbit. The one-sided implication
from the geometric cutoff to the symbol tests suffices to eliminate all
excess stabilizer multiplicities. Identifying the resulting sum with the
specified classical labels additionally uses the reverse implication.
The equalities below keep evaluation, cell comparison, Cartan data and
the maps of the parabolic reduction explicit.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.Catalogue
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl JInduction
open scoped Classical TensorProduct
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source

variable {G H L : Type} [Group G] [Group H] [Finite G] [Finite H] [Fintype L]
  {xs : DualPart} {s : Kind} {i : Branch} {h : DualOrbit xs (root s)}
  {S : Resolution G L} {A : L → Prop} {φ : H →* G}
  (T : Catalogue S φ h i)

/-- Only one direction of the geometric identification is needed to rule
out a lost multiplicity. It is required only at active labels. -/
def testsOn (A : L → Prop) : Prop :=
  ∀ l p q a b, T.code l = name xs s p q a b → Active S A φ l → Match xs s p q

theorem tests_of_cutoff (ht : T.Cutoff A) : T.testsOn A :=
  fun l p q a b he ha ↦ (ht l p q a b he ha.2).mp ha.1

/-- The simultaneous multiplicity is zero or one for the diagram in
question. An embedding suffices, including on split diagonals. -/
theorem active_one (hc : T.testsOn A) (l : L) (ha : Active S A φ l) :
    weight S φ l = 1 := by
  obtain ⟨p,q,a,b,hp,hq,he⟩ := T.fromLabel l
  have hu := T.weight_le l a b hp hq he (hc l p q a b he ha)
  have hl := Nat.pos_of_ne_zero ha.2
  rw [joint_value h] at hu
  split at hu <;> omega

theorem zero_loss [Fintype {l // Active S A φ l}] (hc : T.testsOn A) (m : L → ℕ) :
    supportLoss S A φ m = 0 :=
  (supportLoss_zero_iff m).mpr fun l ha _ ↦ T.active_one hc l ha

/-- The theorem being checked uses the actual stabilizer dimension and an
arbitrary multiplicity function. -/
def zeroLossSpec {G H L : Type} [Group G] [Group H] [Finite G] [Finite H] [Fintype L]
    {xs : DualPart} {s : Kind} {i : Branch} {h : DualOrbit xs (root s)}
    {S : Resolution G L} {A : L → Prop} {φ : H →* G}
    (T : Catalogue S φ h i) [Fintype {l // Active S A φ l}]
    (_ : T.testsOn A) (m : L → ℕ) : Prop :=
  (∑ l : {l // Active S A φ l}, m l.val * (inducedMultiplicity φ 1 (S.action l.val) - 1)) = 0

variable [Fintype (DirectSupport h i)]

theorem classical_sum (ht : T.Cutoff A) (m : L → ℕ) :
    (∑ l with A l, m l * weight S φ l) = ∑ v, m ((T.identify ht).symm v).val := by
  let := Fintype.ofFinite {l // Active S A φ l}
  rw [weighted_split, T.zero_loss (T.tests_of_cutoff ht), add_zero,
    ← Equiv.sum_comp (T.identify ht)]
  simp only [Equiv.symm_apply_apply]

variable {C V X B U W : Type} [Fintype C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ X]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G X}
  {z : Signs} (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)

include e D

/-- No assumption on equality in the weighted bound. -/
theorem upper_7_1 (ht : T.Cutoff A) : Nat.card U ≤ ∑ v, T.homDim ht ρ v :=
  (thm_5_3_le D e).trans_eq (T.classical_sum ht (S.mult ρ))

theorem weighted_7_1 (ht : T.Cutoff A) (hd : D.Compatible) :
    Nat.card U = ∑ v, T.homDim ht ρ v :=
  (thm_5_3 D e hd).trans (T.classical_sum ht (S.mult ρ))

/-- The classical upper bound by the actual set of indices from §8. -/
theorem upper_8_7 (ht : T.Cutoff A) (hc : T.CartanAt ρ z) :
    Nat.card U ≤ Nat.card (Coherent h z i) :=
  (T.upper_7_1 D e ht).trans_eq ((CellSum.paths (T.cartan ht hc)).trans
    (Nat.card_congr (Pieri.prop_8_6 h z i)))

theorem upper_2_27 (ht : T.Cutoff A) (hc : T.CartanAt ρ z)
    (hg : OrbitInput xs (root s)) :
    Nat.card U ≤ decorations xs s * Nat.card (SpecialAt xs s z) :=
  (ClassicalLabels.bound_iff h hg z i _).mpr (T.upper_8_7 D e ht hc)

theorem exact_2_27 (ht : T.Cutoff A) (hc : T.CartanAt ρ z)
    (hg : OrbitInput xs (root s)) (hd : D.Compatible) :
    Nat.card U = decorations xs s * Nat.card (SpecialAt xs s z) :=
  (ClassicalLabels.count_iff h hg z i _).mpr
    (CellSum.cor_8_7 (T.weighted_7_1 D e ht hd) (T.cartan ht hc))

/-- Non-relevance uses the inequality alone. -/
theorem empty_2_20 [Finite U] (ht : T.Cutoff A) (hc : T.CartanAt ρ z)
    (hn : ¬ Relevant xs s z i) : IsEmpty U := by
  apply thm_2_20_empty h hn
  apply le_antisymm (T.upper_8_7 D e ht hc)
  simp [Coherent,hn]

/-- As in §9, the two injections and the commuting diagram are separate
representation-theoretic inputs. The upper bound suffices here as well. -/
theorem reduction_2_20 [Finite U] {Y Z R : Type*} [Finite Y] [Finite R]
    (ht : T.Cutoff A) (hc : T.CartanAt ρ z) (hr : Relevant xs s z i)
    (small : Y → Z) (join : Z × R → U) (ind : Y × R → U)
    (hs : Function.Injective small) (hj : Function.Injective join)
    (commutes : ∀ x y, ind (x,y) = join (small x,y))
    (gl : Nat.card Y = Nat.card (Bad.PAP (badDiagram h) s))
    (residual : Construction.Multiplicity R (good xs s) s (reduced xs s z)) :
    Function.Bijective ind := by
  have hi : Function.Injective ind := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ he
    rw [commutes,commutes] at he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (hj he)
    exact Prod.ext (hs h₁) h₂
  have hu := T.upper_8_7 D e ht hc
  have hr' : Nat.card R = Nat.card (GoodIndex xs s z) :=
    (residual.card h.good).trans (card_family h.good _).symm
  apply TypeA.complete hi
  apply le_antisymm (Nat.card_le_card_of_injective ind hi)
  rw [Nat.card_prod, gl, hr']
  rwa [Nat.card_congr (leviEquiv h hr), Nat.card_prod] at hu

end BMSZ.Counting.Continuation.Catalogue
