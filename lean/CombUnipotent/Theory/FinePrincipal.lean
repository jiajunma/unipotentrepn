import CombUnipotent.Theory.FineSubquotient
import CombUnipotent.Theory.FineConcrete

/-! # Identify the fine constituent using the full minimal principal series -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open UnitaryLift (ShortExact)
namespace CharacterSpace

variable {G M I J : Type} [Group G] [Group M] {X : CharacterSpace G}
    {Y : CharacterSpace M} {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
    {π : I → Action G} {σ : J → Action M} {w v : I →₀ ℕ} {A : Action G}

variable {r : X.Block I} {c : FineExterior.Family X}

/-- The minimal principal series, before passing to the actual bad
parabolic. Its fine label is read on its own composition series. -/
structure Principal (c : FineExterior.Family X) (r : X.Block I) (A : Action G) where
  full : Action G
  kernel : Action G
  quotient : ShortExact kernel full A
  total : I →₀ ℕ
  complement : I →₀ ℕ
  principal : X.Filtration r.π full total
  rest : X.Filtration r.π kernel complement
  picture : FineExterior.Model full c

namespace Principal

variable (p : Principal c r A)

omit hCharacterIndependent hCharacterAdditive in
theorem finite : c.Admissible p.full := p.picture.one.1

omit hCharacterIndependent hCharacterAdditive in
theorem one : c.degree p.full = 1 := p.picture.one.2

def carries (j : I) : Prop := j ∈ p.total.support ∧ 0 < c.degree (r.π j)

omit hCharacterIndependent hCharacterAdditive in
theorem unique {i j : I} (hi : p.carries i) (hj : p.carries j) : i = j := by
  by_contra h
  let m (l : I) := p.total l * c.degree (r.π l)
  have h₂ : 2 ≤ ∑ l ∈ p.total.support, m l := by
    have hs : ({i,j} : Finset I) ⊆ p.total.support :=
      Finset.insert_subset hi.1 (Finset.singleton_subset_iff.mpr hj.1)
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := m) hs
      (fun _ _ _ ↦ Nat.zero_le _))
    rw [Finset.sum_pair h]
    exact Nat.add_le_add
      (Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi.1)) hi.2)
      (Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj.1)) hj.2)
  have he : ∑ l ∈ p.total.support, m l = 1 := (c.formula p.principal p.finite).symm.trans p.one
  omega

theorem quotient_carries (hx : X ∈ D.characters G) (f : X.Filtration r.π A w)
    {j : I} (hj : j ∈ w.support) (hd : 0 < c.degree (r.π j)) : p.carries j := by
  refine ⟨?_,hd⟩
  rw [Filtration.extension hx p.quotient p.rest p.principal f,Finsupp.mem_support_iff,
    add_apply]
  exact (Nat.add_pos_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))).ne'

end Principal
end CharacterSpace

end BMSZ.Theory
