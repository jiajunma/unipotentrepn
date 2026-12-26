import CombUnipotent.Continuation.Families

/-! # The order bounds on paired cells imply the equality in Theorem 5.3 -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable [Finite G] {J L Ω : Type} [Fintype L] [PartialOrder Ω]
  {r : J → G} {χ : G →* ℂ} {S : Resolution G L}
  {C X : Type} [Fintype C] [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G X} {A : L → Prop}

namespace Families
variable (F : Families S r χ Ω)

/-- One weak Vogan dual is needed for each Harish-Chandra cell. -/
def Paired (ρ : Representation ℂ G V) (a : L) : Prop :=
  F.Attached ρ a ∧ ∃ (Y : FDRep ℂ G) (b : L), F.Attached (realize Y) b ∧
    Nonempty ((realize Y).Equiv (twist χ ρ))

theorem cor_4_24 {a : L} (hp : F.Paired ρ a) (l : L) (hl : S.mult ρ l ≠ 0) :
    F.family l = F.family a := by
  obtain ⟨ha,Y,b,hb,⟨e⟩⟩ := hp
  exact F.thm_4_23 e ha hb l hl

/-- Construct the cutoff with the one-sided bound. An upper set for
the two-sided order corresponds to a closed set of nilpotent orbits. -/
def cut (A : L → Prop) (hA : ∀ a l, F.family a ≤ F.family l → A a → A l)
    (cells : C → FDRep ℂ G) (special : C → L)
    (total : ByCells ρ cells)
    (slice : ByCells τ (fun c : {c // A (special c)} ↦ cells c.val))
    (hb : ∀ c, F.Bounds (realize (cells c)) (special c)) : Cut S A C ρ τ where
  cells := cells
  special := special
  total := total
  slice := slice
  below c l ha hl := hA _ _ (hb c l hl) ha

omit [FiniteDimensional ℂ V] in
theorem compatible (D : Cut S A C ρ τ) (hf : ∀ l m, F.family l = F.family m → (A l ↔ A m))
    (hp : ∀ c, F.Paired (realize (D.cells c)) (D.special c)) : D.Compatible :=
  fun c l h ↦ hf _ _ (F.cor_4_24 (hp c) l h).symm

omit [FiniteDimensional ℂ V] in
theorem attach {I K Z E : Type} [Fintype I] [Nonempty I] [Finite K] [Fintype Z]
    (a : L) (ha : F.special a) (hb : F.Bounds ρ a)
    (P : Edges I Z E) (h : P.Connected)
    (M : Graph r χ ρ I) {N : Graph r χ τ K} (T : Goldie N (S.action a) Z)
    (hd : ∀ i, M.descent i = T.desc (P.left i)) : F.Attached ρ a :=
  ⟨ha,hb,P.special_tau h M T hd⟩

end Families

end BMSZ.Counting.Continuation
