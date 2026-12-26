import CombUnipotent.JInduction.Central
import CombUnipotent.Specht.RenameLabel
import CombUnipotent.Specht.Source

/-! # Resolution on two Weyl factors and on an arbitrary signed alphabet -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

namespace Resolution
variable {G H ι κ : Type} [Group G] [Group H] [Finite G] [Finite H]
  [Fintype ι] [Fintype κ] (S : Resolution G ι) (T : Resolution H κ)

theorem outer_simple (i : ι) (j : κ) : (outer (S.action i) (T.action j)).IsIrreducible := by
  have : (S.action i).IsIrreducible := S.simple i
  have : (T.action j).IsIrreducible := T.simple j
  apply simple_of_end
  rw [outer_hom, IsIrreducible.finrank_intertwiningMap_self,
    IsIrreducible.finrank_intertwiningMap_self, one_mul]

theorem regular_action (g : G) : (∑ i, (S.action i).character 1 * (S.action i).character g) =
    if g = 1 then (Nat.card G : ℂ) else 0 := S.regular g

def tensor : Resolution (G × H) (ι × κ) where
  rep p := FDRep.of (outer (S.action p.1) (T.action p.2))
  simple p := S.outer_simple T p.1 p.2
  regular := by
    rintro ⟨g,h⟩
    change (∑ p : ι × κ, (outer (S.action p.1) (T.action p.2)).character (1,1) *
      (outer (S.action p.1) (T.action p.2)).character (g,h)) =
        _
    have hv : (g,h) = (1 : G × H) ↔ g = 1 ∧ h = 1 := (Prod.mk.injEq g h 1 1).to_iff
    rw [Fintype.sum_prod_type]
    calc
      _ = (∑ i, (S.action i).character 1 * (S.action i).character g) *
          (∑ j, (T.action j).character 1 * (T.action j).character h) := by
        rw [sum_mul_sum]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
        rw [char_outer, char_outer, mul_mul_mul_comm]
      _ = _ := by
        rw [S.regular_action, T.regular_action, Nat.card_prod, Nat.cast_mul, hv]
        by_cases hg : g = 1 <;> by_cases hh : h = 1 <;> simp [hg, hh]

end Resolution

variable (K : Type) [Fintype K]

abbrev chart (i : Wreath.Index (Fintype.card K)) :=
  (cuts i.1).trans (Fintype.equivFin K).symm

def signed : Resolution (SignedPerm K) (Wreath.Index (Fintype.card K)) where
  rep i := FDRep.of (label (chart K i) i.2.1 i.2.2)
  simple i := label_simple _ _ _
  regular := by
    let d := (Fintype.equivFin K).symm
    let e := signedCongr d
    intro g
    obtain ⟨g,rfl⟩ := e.surjective g
    have he (i : Wreath.Index (Fintype.card K)) (l : SignedPerm (Fin (Fintype.card K))) :
        (label (chart K i) i.2.1 i.2.2).character (e l) = (model i).character l :=
      bi_rename (cuts i.1) d (pairYoung i.2.1 i.2.2) l
    change (∑ i, (label (chart K i) i.2.1 i.2.2).character 1 *
      (label (chart K i) i.2.1 i.2.2).character (e g)) = _
    have h1 (i : Wreath.Index (Fintype.card K)) :
        (label (chart K i) i.2.1 i.2.2).character 1 = (model i).character 1 := by
      simpa using he i 1
    simp only [h1, he, regular_model, map_eq_one_iff e e.injective,
      Nat.card_congr e.toEquiv]

abbrev pair {n : ℕ} (i : Wreath.Index n) :=
  (partitionDiagram i.2.1, partitionDiagram i.2.2)

theorem pair_injective {n : ℕ} : Function.Injective (pair (n := n)) := by
  rintro ⟨r,p,q⟩ ⟨s,t,u⟩ h
  have hrs : r = s := Fin.ext (by
    simpa only [pair, partitionDiagram_card] using congrArg (fun p ↦ p.2.card) h)
  subst s
  simp only [pair, Prod.mk.injEq] at h
  rw [partitionDiagram_injective h.1, partitionDiagram_injective h.2]

theorem pair_exists {n : ℕ} (P Q : YoungDiagram) (h : P.card + Q.card = n) :
    ∃ i : Wreath.Index n, pair i = (P,Q) := by
  let r : Fin (n+1) := ⟨Q.card, by omega⟩
  obtain ⟨p,hp⟩ := Pieri.partition_of_card (P := P) (show P.card = n-r.val by
    dsimp [r]; omega)
  exact ⟨⟨r,p,Source.part Q⟩, Prod.ext hp (Source.part_eq _)⟩

theorem test_decomposition (S : Source) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (SignedPerm S.K) V) :
    inducedMultiplicity S.incl S.χ ρ =
      ∑ i, (signed S.K).mult ρ i * S.mult (pair i).1 (pair i).2 := by
  rw [(signed S.K).induction]
  exact sum_congr rfl fun i _ ↦ congrArg (_ * ·)
    (S.mult_label (chart S.K i) i.2.1 i.2.2).symm

theorem pair_rank {n : ℕ} (i : Wreath.Index n) : (pair i).1.card + (pair i).2.card = n := by
  simp only [partitionDiagram_card]
  omega

/-- The signed multiplicity test on a restriction to two blocks. -/
theorem tensor_test (S T : Source) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (SignedPerm S.K × SignedPerm T.K) V) :
    inducedMultiplicity (S.incl.prodMap T.incl) (pairChar S.χ T.χ) ρ =
      ∑ i, ∑ j, ((signed S.K).tensor (signed T.K)).mult ρ (i,j) *
        (S.mult (pair i).1 (pair i).2 * T.mult (pair j).1 (pair j).2) := by
  rw [((signed S.K).tensor (signed T.K)).induction, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ congrArg (_ * ·) ?_
  rw [S.mult_label (chart S.K i) i.2.1 i.2.2, T.mult_label (chart T.K j) j.2.1 j.2.2]
  exact outer_mult _ _ _ _ _ _

end BMSZ.Counting.JInduction
