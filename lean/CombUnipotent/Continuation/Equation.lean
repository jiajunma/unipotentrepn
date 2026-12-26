import CombUnipotent.Continuation.Matching

/-! # From evaluation on the wall and the weak Vogan duals to Counting (7.2) -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
variable {xs : DualPart} {s : Kind} {i : Branch} {p q : Pair}
variable [Finite G] [Finite H] {L C : Type} [Fintype L] [Fintype C]
  {X B U W : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ X]
  {S : Resolution G L} {A : L → Prop} {φ : H →* G}
  {ρ : Representation ℂ G V} {τ : Representation ℂ G X}
  {J Ω : Type} [PartialOrder Ω] {r : J → G} {χ : G →* ℂ}
  {h : DualOrbit xs (root s)} {z : Signs}

namespace Catalogue
variable (T : Catalogue S φ h i) (ht : T.Cutoff A)

def homDim (ht : T.Cutoff A) (ρ : Representation ℂ G V) (v : DirectSupport h i) :=
  S.mult ρ ((T.identify ht).symm v).val

omit [FiniteDimensional ℂ V] in
theorem homDim_at (ht : T.Cutoff A) (ρ : Representation ℂ G V)
    (l : L) (v : DirectSupport h i) (hl : T.code l = v.val) :
    T.homDim ht ρ v = S.mult ρ l := by
  have he : T.code ((T.identify ht).symm v).val = T.code l := by
    rw [← T.code_identify ht,Equiv.apply_symm_apply,hl]
  rw [homDim,T.inj he]

variable [Fintype (DirectSupport h i)]
  (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)

include e D in
theorem eq_7_2_le (ht : T.Cutoff A) : Nat.card U ≤ ∑ v, T.homDim ht ρ v := by
  let := Fintype.ofFinite {l // Active S A φ l}
  rw [← Equiv.sum_comp (T.identify ht)]
  simp only [homDim,Equiv.symm_apply_apply]
  exact cor_5_4_le D e (T.thin ht)

include e in
theorem eq_7_2 (ht : T.Cutoff A) (F : Families S r χ Ω)
    (hf : ∀ l m, F.family l = F.family m → (A l ↔ A m))
    (hp : ∀ c, F.Paired (realize (D.cells c)) (D.special c)) :
    Nat.card U = ∑ v, T.homDim ht ρ v := by
  let := Fintype.ofFinite {l // Active S A φ l}
  rw [← Equiv.sum_comp (T.identify ht)]
  simp only [homDim,Equiv.symm_apply_apply]
  exact cor_5_4 D e (F.compatible D hf hp) (T.thin ht)

/-- The individual Cartan comparison can be checked in the original
resolution. No enumeration of the representatives of the cell is needed. -/
def CartanAt (ρ : Representation ℂ G V) (z : Signs) : Prop :=
  ∀ l u, T.code l = parameter h i u →
    S.mult ρ l = Nat.card (CellSum.summand h i z u)

omit [FiniteDimensional ℂ V] [Fintype (DirectSupport h i)] in
theorem cartan (ht : T.Cutoff A) (hc : T.CartanAt ρ z) :
    CellSum.Cartan h i z (T.homDim ht ρ) := by
  intro u
  apply hc
  rw [← T.code_identify ht,Equiv.apply_symm_apply,directCell_apply]

include e in
theorem validated (ht : T.Cutoff A) (F : Families S r χ Ω)
    (hf : ∀ l m, F.family l = F.family m → (A l ↔ A m))
    (hp : ∀ c, F.Paired (realize (D.cells c)) (D.special c))
    (hc : T.CartanAt ρ z) (hz : Form xs s z) :
    count? xs s z i = some (Nat.card U) :=
  CellSum.validated hz (T.eq_7_2 D e ht F hf hp) (T.cartan ht hc)

include e in
theorem count_of_evaluation (ht : T.Cutoff A) (F : Families S r χ Ω)
    (hf : ∀ l m, F.family l = F.family m → (A l ↔ A m))
    (hp : ∀ c, F.Paired (realize (D.cells c)) (D.special c))
    (hc : T.CartanAt ρ z) :
    Nat.card U = count xs s z i :=
  (CellSum.cor_8_7 (T.eq_7_2 D e ht F hf hp) (T.cartan ht hc)).trans
    (count_spec h z i).symm

end Catalogue

end BMSZ.Counting.Continuation
