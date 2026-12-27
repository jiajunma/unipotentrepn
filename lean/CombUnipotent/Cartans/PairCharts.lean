import CombUnipotent.Cartans.HalfCharts

/-! # Changing charts and multiplying the Cartan sources -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {G H V W : Type} [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ H W}
  {f : G → ℂ} {g : H → ℂ} {A B : Option Block}

def external (f : G → ℂ) (g : H → ℂ) (x : G × H) := f x.1 * g x.2

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem Matches.transfer (e : H ≃* G) (h : Matches ρ f A) (hs : ∀ x, g x = f (e x))
    (hc : ∀ x, σ.character x = ρ.character (e x)) :
    Matches σ g A := by
  cases A with
  | none => exact fun x ↦ (hs x).trans (h (e x))
  | some a =>
    obtain ⟨d,hd,ha⟩ := h
    exact ⟨e.trans d,fun x ↦ (hs x).trans (hd (e x)),fun x ↦ (hc x).trans (ha (e x))⟩

theorem Matches.product (h : Matches ρ f A) (k : Matches σ g B) :
    Matches (outer ρ σ) (external f g) (tensor A B) := by
  cases A with
  | none =>
    intro x
    rw [external,h x.1,zero_mul]
  | some a =>
    cases B with
    | none =>
      intro x
      rw [external,k x.2,mul_zero]
    | some b =>
      obtain ⟨d,hd,ha⟩ := h
      obtain ⟨e,he,hb⟩ := k
      refine ⟨d.prodCongr e,?_,?_⟩
      · rintro ⟨x,y⟩
        exact (congrArg₂ (· * ·) (hd x) (he y)).trans
          (char_outer (realize a.source) (realize b.source) (d x) (e y)).symm
      · rintro ⟨x,y⟩
        exact (char_outer ρ σ x y).trans ((congrArg₂ (· * ·) (ha x) (hb y)).trans
          (char_outer (realize a.label) (realize b.label) (d x) (e y)).symm)

end BMSZ.Counting.Cartans
