import CombUnipotent.Theory.FineCartanRows

/-! # The ordered split parameter on the upper triangular group -/

noncomputable section

namespace BMSZ.Theory.FineCartan
open BMSZ.Orbit
open GoodUnitary (Slots)
open GLUnitary (standard Piece)
open Counting Counting.BlockSigns TypeA FineMatrix
open scoped Classical

open GLPrincipal (upper diagonal term sgn)
open GLUnitary (block signDet realCharacter)
variable {n : ℕ}

/-- Projection of the minimal real parabolic onto its singleton GL factors. -/
def torus (n : ℕ) : standard (ones n) ℝ →* upper (ones n) where
  toFun q := ⟨GLUnitary.project _ _ q,by
    intro j i k h
    exact (h.ne ((single j).elim _ _)).elim⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem torus_continuous (n : ℕ) : Continuous (torus n) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun j ↦ GLUnitary.block_continuous _ j

theorem diagonal_entry (q : standard (ones n) ℝ) (t : Slots (ones n)) :
    diagonal (torus n q) t = q.val.val t t := rfl

theorem compact_entry {q : standard (ones n) ℝ} (ho : FineExterior.Orth q)
    (t : Slots (ones n)) : |diagonal (torus n q) t| = 1 := by
  let : Unique (Piece (ones n) t.1) := ⟨⟨t.2⟩,fun _ ↦ (single t.1).elim _ _⟩
  have he : signDet _ (block (ones n) ℝ t.1 q) = (diagonal (torus n q) t : ℂ) := by
    rw [ho.character]
    change (((torus n q).val t.1).val.det : ℂ) = _
    rw [GLPrincipal.diagonal_product,Fintype.prod_unique]
    rfl
  have h := GLUnitary.signDet_cases (block (ones n) ℝ t.1 q)
  rw [he] at h
  rcases h with h|h
  · have e := Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
    rw [e,abs_one]
  · have e : diagonal (torus n q) t = -1 := by exact_mod_cast h
    rw [e,abs_neg,abs_one]

/-- The split character on the triangular real matrices, before pulling
back to the classical minimal parabolic. -/
def character (x : Param (Fin n)) : standard (ones n) ℝ →* ℂ :=
  (GLPrincipal.character x (index n).symm).comp (torus n)

theorem character_continuous (x : Param (Fin n)) : Continuous (character x) :=
  (GLPrincipal.character_continuous _ _).comp (torus_continuous n)

theorem character_formula (x : Param (Fin n)) (q : standard (ones n) ℝ) :
    character x q =
      ∏ i : Fin n, term x i (q.val.val (index n i) (index n i)) := by
  change (∏ t : Slots (ones n), term x ((index n).symm t) (diagonal (torus n q) t)) = _
  rw [← (index n).prod_comp]
  simp only [Equiv.symm_apply_apply,diagonal_entry]

/-- The exponents disappear on the actual compact intersection. -/
theorem restriction {x : Param (Fin n)} {l : ℕ}
    (h : ∀ t : Slots (ones n), x.δ ((index n).symm t) = (paint n l).sign t.1)
    {q : standard (ones n) ℝ} (ho : FineExterior.Orth q) :
    character x q = realCharacter (paint n l) q := by
  change (∏ t : Slots (ones n), term x ((index n).symm t) (diagonal (torus n q) t)) =
    GLPrincipal.signs (paint n l) (torus n q).val
  rw [GLPrincipal.signs_diagonal]
  apply Finset.prod_congr rfl
  intro t _
  rw [term,h,compact_entry ho,Complex.ofReal_one,Complex.one_cpow,mul_one]

theorem split_restrict {xs : DualPart} {s : Analysis.Kind}
    (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    {q : standard (ones (nb xs s)) ℝ} (ho : FineExterior.Orth q) :
    character (splitParam h a) q = realCharacter (paint (nb xs s) (rank h a)) q :=
  restriction (ordered_sign h a) ho

end BMSZ.Theory.FineCartan
