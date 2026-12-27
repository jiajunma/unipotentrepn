import CombUnipotent.Cartans.FamilyRows

/-! # From conjugate stabilizers to integral row comparisons -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open Orbit Symbols Continuation
open scoped Classical

open Wreath.Source
variable {A B G : Type} [Group A] [Group B] [Group G]

/-- A change of frame and of orbit representative, recorded on the
actual stabilizers and imaginary signs before taking any trace. -/
structure InducingChange (e : A ≃* B) (L : Line A) (M : Line B) where
  base : B
  small : L.K ≃ M.K
  square (x : L.K) : base * M.incl (small x) = e (L.incl x) * base
  sign (x : L.K) : M.sign (small x) = L.sign x

variable {e : A ≃* B} {L : Line A} {M N : Line B}

/-- Replace a stabilizer by an abstract presentation of the same subgroup. -/
def InducingChange.present (F : InducingChange e L M) (p : N.K ≃ M.K)
    (hi : ∀ x, M.incl (p x) = N.incl x) (hs : ∀ x, M.sign (p x) = N.sign x) :
    InducingChange e L N where
  base := F.base
  small := F.small.trans p.symm
  square x := by
    change F.base * N.incl (p.symm (F.small x)) = _
    rw [← hi,apply_symm_apply,F.square]
  sign x := by
    change N.sign (p.symm (F.small x)) = _
    rw [← hs,apply_symm_apply,F.sign]


/-- The line on an orbit stabilizer, in its actual ambient group. -/
def onSubgroup [Finite A] (P : Subgroup A) (χ : P →* ℂ) : Line A :=
  ⟨P,P.subtype,Subtype.val_injective,χ⟩

/-- It suffices to compare the real Weyl elements which bring a frame
back to itself. The normalizer map need only be surjective. -/
theorem compare_returns [Finite A] [Finite B] {X Y : Type}
    {P : Subgroup A} {Q : Subgroup B} {χ : P →* ℂ} {ψ : Q →* ℂ}
    {r : A → X → Prop} {s : B → Y → Prop}
    (hP : ∀ w, w ∈ P ↔ ∃ x, r w x) (hQ : ∀ w, w ∈ Q ↔ ∃ y, s w y)
    (ρ : A ≃* B) (u : B) (f : X → Y) (hf : Function.Surjective f)
    (he : ∀ w x, r w x ↔ s (u * ρ w * u⁻¹) (f x))
    (hs : ∀ (x : P) (y : Q), y.val = u * ρ x.val * u⁻¹ → ψ y = χ x) :
    Nonempty (InducingChange ρ (onSubgroup P χ) (onSubgroup Q ψ)) := by
  let D := ρ.toEquiv.trans (MulAut.conj u).toEquiv
  let p : P ≃ Q := Equiv.subtypeEquiv D fun w ↦ by
    rw [hP,hQ]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨f x,(he w x).mp hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨x,(he w x).mpr hy⟩
  refine ⟨⟨u⁻¹,p,?_,fun x ↦ hs x (p x) rfl⟩⟩
  intro x
  change u⁻¹ * (u * ρ x.val * u⁻¹) = ρ x.val * u⁻¹
  rw [mul_assoc u,inv_mul_cancel_left]

variable {c d : Component} {S T : Source}

/-- The two rank tests in the literal source row also fix its relabelling
of the integral subgroup. -/
theorem aligned_pair (R : Row G) (D : G ≃* factorGroup c × factorGroup d)
    {hi : Function.Injective S.incl} {hj : Function.Injective T.incl}
    (hc : c.S.rank = S.rank) (hd : d.S.rank = T.rank)
    (ρ : R.W ≃* SignedPerm S.K × SignedPerm T.K)
    (hρ : ∀ x, ρ (R.incl x) = (rename (Fintype.equivOfCardEq hc) (D x).1.val,
      rename (Fintype.equivOfCardEq hd) (D x).2.val))
    (he : Nonempty (InducingChange ρ R.line ((lineOf S hi).prod (lineOf T hj)))) :
    Aligned D R (pairRows (rowOf c S hi) (rowOf d T hj)) := by
  unfold rowOf
  rw [dite_eq_left hc,dite_eq_left hd]
  obtain ⟨Z⟩ := he
  exact ⟨_,rfl,⟨⟨ρ,hρ,Z.base,Z.small,Z.square,Z.sign⟩⟩⟩

theorem empty_bad (hi : Function.Injective S.incl) (hj : Function.Injective T.incl)
    (h : S.rank ≠ c.S.rank) :
    pairRows (rowOf c S hi) (rowOf d T hj) = none := by
  unfold rowOf
  rw [dite_eq_right (Ne.symm h)]
  rfl

end BMSZ.Counting.Cartans
