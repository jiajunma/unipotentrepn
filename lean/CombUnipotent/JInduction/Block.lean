import CombUnipotent.JInduction.Triangular

/-! # Leading multiplicity for two arbitrary signed block labels -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open DualPart Symbols Roots

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {a c d f m n : ℕ}

section
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ H W)

def productRep : FDRep ℂ (G × H) := FDRep.of (outer ρ σ)

abbrev product := realize (productRep ρ σ)

theorem product_char (x : G × H) :
    (product ρ σ).character x = ρ.character x.1 * σ.character x.2 :=
  char_outer ρ σ x.1 x.2

end

theorem label_char {a' c' : ℕ} (e : Fin a ⊕ Fin c ≃ I) (e' : Fin a' ⊕ Fin c' ≃ I)
    (p : Nat.Partition a) (q : Nat.Partition c) (p' : Nat.Partition a') (q' : Nat.Partition c')
    (he : target p q = target p' q') :
    (label e p q).character = (label e' p' q').character := by
  have ha : a = a' := by
    simpa only [target, partitionDiagram_card] using congrArg (fun t ↦ t.1.card) he
  have hc : c = c' := by
    simpa only [target, partitionDiagram_card] using congrArg (fun t ↦ t.2.card) he
  subst a' c'
  obtain ⟨hp,hq⟩ := Prod.mk.inj he
  rw [partitionDiagram_injective hp, partitionDiagram_injective hq]
  exact change_character _ _ _

theorem index_label (e : Fin a ⊕ Fin c ≃ I) (p : Nat.Partition a) (q : Nat.Partition c) :
    ∃ i : Indices I, pair i = target p q ∧
      (label e p q).character = ((signed I).action i).character := by
  obtain ⟨i,hi⟩ := pair_exists (n := Fintype.card I) (partitionDiagram p) (partitionDiagram q)
    (by simpa only [partitionDiagram_card, Fintype.card_sum, Fintype.card_fin]
          using Fintype.card_congr e)
  exact ⟨i, hi, label_char e (chart I i) _ _ i.2.1 i.2.2 hi.symm⟩

theorem block_char (w : I ⊕ J ≃ K) (z : Fin m ⊕ Fin n ≃ K)
    (u : Nat.Partition m) (v : Nat.Partition n) :
    Representation.character ((label z u v).comp (block w)) =
      Representation.character ((label (z.trans w.symm) u v).comp blocks) := by
  funext g
  change (label z u v).character (rename w (blocks g)) =
    (label (z.trans w.symm) u v).character (blocks g)
  rw [show (label z u v).character =
      (label ((z.trans w.symm).trans w) u v).character from change_character _ _ _]
  exact bi_rename _ _ _ _

/-- The true restriction multiplicity on arbitrary coordinate sets. The condition
on b retains every constituent at or below the first possible polynomial degree. -/
theorem block_leading (w : I ⊕ J ≃ K) (e : Fin a ⊕ Fin c ≃ I)
    (l : Fin d ⊕ Fin f ≃ J) (z : Fin m ⊕ Fin n ≃ K)
    (p : Nat.Partition a) (q : Nat.Partition c) (r : Nat.Partition d) (s : Nat.Partition f)
    (u : Nat.Partition m) (v : Nat.Partition n)
    (hd : b (target u v) ≤ b (target p q) + b (target r s)) :
    finrank ℂ ((product (label e p q) (label l r s)).IntertwiningMap
      ((label z u v).comp (block w))) =
        if target u v = joinRows (target p q) (target r s) then 1 else 0 := by
  obtain ⟨i,hi,hei⟩ := index_label e p q
  obtain ⟨j,hj,hej⟩ := index_label l r s
  rw [← hi, ← hj, ← b_join] at hd
  refine Eq.trans (b := restricted (z.trans w.symm) u v (i,j)) ?_ ?_
  · change _ = finrank ℂ ((product ((signed I).action i) ((signed J).action j)).IntertwiningMap
      ((label (z.trans w.symm) u v).comp blocks))
    have ho : (product (label e p q) (label l r s)).character =
        (product ((signed I).action i) ((signed J).action j)).character := by
      funext x
      obtain ⟨g,h⟩ := x
      rw [product_char, product_char, hei, hej]
    refine Eq.trans (hom_same_char _ _ _ (block_char w z u v)) ?_
    rw [hom_symm (product (label e p q) (label l r s)),
      hom_symm (product ((signed I).action i) ((signed J).action j))]
    exact hom_same_char _ _ _ ho
  · rw [leading (z.trans w.symm) u v (i,j) hd]
    simp only [two, hi, hj]

end BMSZ.Counting.JInduction
