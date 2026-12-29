import CombUnipotent.CountingProof.SymplecticAction
import CombUnipotent.CountingProof.UnitaryCoverings

/-! # Symplectic blocks in signed coordinates

The same permutation adds the positive and negative coordinates.
It therefore commutes with the two real structures. A diagonal
unitary matrix commutes with the ambient real structure exactly
when each factor commutes with its own real structure.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

variable {m n : ℕ}

abbrev cut (m n : ℕ) :
    V (balanced (m+n)) ≃ₗ[ℂ] V (balanced m) × V (balanced n) :=
  split false (balanced m) (balanced n)

abbrev unitarySum (m n : ℕ) :
    group (balanced m) × group (balanced n) →* group (balanced (m+n)) :=
  merge (b := balanced m) (g := balanced n) false (by simp)

theorem cut_exchange (m n : ℕ) (x : V (balanced (m+n))) :
    cut m n (exchange (m+n) x) =
      (exchange m (cut m n x).1, exchange n (cut m n x).2) := by
  apply Prod.ext <;> funext i <;> cases i <;> rfl

theorem cut_action (a : group (balanced m)) (b : group (balanced n))
    (x : V (balanced (m+n))) :
    cut m n (projection _ (unitarySum m n (a, b)) *ᵥ x) =
      (projection _ a *ᵥ (cut m n x).1, projection _ b *ᵥ (cut m n x).2) := by
  exact Prod.ext (diagonal_left (cv := false) (projection _ a) (projection _ b) x)
    (diagonal_right (cv := false) (projection _ a) (projection _ b) x)

theorem sum_real (a : group (balanced m)) (b : group (balanced n)) :
    unitarySum m n (a, b) ∈ symp (m+n) ↔ a ∈ symp m ∧ b ∈ symp n := by
  rw [mem_symp, mem_symp, mem_symp]
  have eq (x y : V (balanced (m+n))) : x = y ↔ cut m n x = cut m n y :=
    (cut m n).injective.eq_iff.symm
  simp only [eq, cut_exchange, cut_action]
  constructor
  · intro h
    constructor
    · intro x
      obtain ⟨v, hv⟩ := (cut m n).surjective (x, 0)
      simpa only [hv] using congrArg Prod.fst (h v)
    · intro y
      obtain ⟨v, hv⟩ := (cut m n).surjective (0, y)
      simpa only [hv] using congrArg Prod.snd (h v)
  · rintro ⟨ha, hb⟩ v
    exact Prod.ext (ha _) (hb _)

def sympSum (m n : ℕ) : symp m × symp n →* symp (m+n) where
  toFun x := ⟨unitarySum m n (x.1.val, x.2.val),
    (sum_real _ _).mpr ⟨x.1.property, x.2.property⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul (unitarySum m n)
    (x.1.val, x.2.val) (y.1.val, y.2.val))

end BMSZ.Counting.Metaplectic
