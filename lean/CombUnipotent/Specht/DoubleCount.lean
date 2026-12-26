import CombUnipotent.Specht.DoubleLabels

/-! # The oriented diagonal test on a partition without a supplied spectral hypothesis -/

noncomputable section

namespace BMSZ.Counting.Diagonal
open Equiv SignedPerm Paired OAI.Saxl Finset
open scoped Classical
variable {n : ℕ} {P : YoungDiagram} (t : Tableau n P)

open Orbit DualPart

variable {xs : DualPart} {z : Signs}

/-- Use precisely the size and the first diagram in (8.6). The second
diagram agrees with it by label_Dstar. -/
theorem exceptional (h : DualOrbit xs (root .Dstar)) (hz : Form xs .Dstar z)
    (hex : Exceptional xs .Dstar)
    (t : Tableau n (Bad.shapes (badDiagram (s := .Dstar) h)).1)
    (M : Metric (spechtRep t)) (e : Letters n → Bool) :
    let d := bad_halves (s := .Dstar) h rfl
    let x := signed t d e
    let a := parity (signOf x)
    M.stabilizerMult (signed_weight t d e).nonzero a = 1 ∧
    M.stabilizerMult (signed_weight t d e).nonzero (-a) = 0 ∧
    M.orientedMultiplicity a =
      count xs .Dstar z (branch (nb xs .Dstar) #(univ.filter fun i ↦ e i = true)) := by
  let := specht_irreducible t
  have hn : nb xs .Dstar = 2 * Fintype.card (Fin n) :=
    (Bad.label_Dstar h).2.1.symm.trans
      (congrArg (2 * ·) (by simpa using Fintype.card_congr t.symm))
  let d := bad_halves (s := .Dstar) h rfl
  have hm := choose_branch M (signed_weight t d e)
  have hc := M.exceptional_weight h hz hex hn (signed t d e)
  rw [signed_count] at hc
  exact ⟨hm.1,hm.2,hc⟩

theorem metaplectic (h : OrbitInput xs .M) (hp : primitivePairs xs .M = ∅)
    (t : Tableau n (shapes xs .M ∅).1)
    (M : Metric (spechtRep t)) :
    let e := fun _ : Letters n ↦ false
    M.stabilizerMult (signed_weight t (meta_halves h) e).nonzero 1 = 1 ∧
    M.orientedMultiplicity 1 = if branch (xs.sum/2) 0 = .I then 1 else 0 := by
  have ht : (shapes xs .M ∅).1.card = n := by simpa using Fintype.card_congr t.symm
  have he : branch (xs.sum/2) 0 = .I ↔ n % 2 = 0 := by
    rw [Weyl.type_I h hp,ht]
  have hs := match_8_5 M (signed_weight t (meta_halves h) (fun _ ↦ false))
    (fun i ↦ by rw [signed,weight_position]; simp)
  exact ⟨hs.1,hs.2.trans (if_congr he.symm rfl rfl)⟩

end BMSZ.Counting.Diagonal
