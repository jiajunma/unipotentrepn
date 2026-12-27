import CombUnipotent.Cartans.SpPeriods
import CombUnipotent.Cartans.BAllFrames

/-! # The compact permutation block and imaginary sign of the symplectic Cartan -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

open Sum

variable {T A : Type} {k : ℕ}

/-- For both real forms the compact block has only permutations. -/
abbrev Normal (T A : Type) (k : ℕ) := (H T × SignedPerm A) × Perm (Fin k)

def expand : Normal T A k →* RealWeyl T A (Fin k) (Fin 0) :=
  (MonoidHom.inl _ _).comp ((MonoidHom.id _).prodMap permute)

theorem expand_injective : Function.Injective (expand (T := T) (A := A) (k := k)) := by
  intro x y h
  exact Prod.ext (congrArg (fun a ↦ a.1.1) h) (congrArg (fun a ↦ a.1.2.π) h)

def includeNormal : Normal T A k →* SignedPerm (Space T A k) := realIncl.comp expand

theorem includeNormal_injective :
    Function.Injective (includeNormal (T := T) (A := A) (k := k)) :=
  realIncl_injective.comp expand_injective

instance : MulAction (Normal T A k) (Assignment T A) :=
  MulAction.compHom _ expand

/-- On noncompact axes the stored Boolean always means half-integral.
The compact block has fixed residue, zero in the linear group, one half
in the genuine cover. -/
def halves (m : Bool) (x : Assignment T A) : Space T A k → Bool
  | .inl p => x.pairs p.1
  | .inr (.inl _) => m
  | .inr (.inr i) => (x.split i).half

def goodAt (m : Bool) (x : Assignment T A) (i : Space T A k) : Bool :=
  halves m x i == m

theorem halves_image (m : Bool) (g : Normal T A k) (x : Assignment T A)
    (i : Space T A k) :
    halves m (g • x) ((includeNormal g).π i) = halves m x i := by
  rcases i with ⟨t,b⟩|(a|i)
  · exact Assignment.goodAt_image (expand g) x (inl (t,b))
  · rfl
  · exact Assignment.goodAt_image (expand g) x (inr (inr i))

theorem goodAt_image (m : Bool) (g : Normal T A k) (x : Assignment T A)
    (i : Space T A k) :
    goodAt m (g • x) ((includeNormal g).π i) = goodAt m x i := by
  rw [goodAt,goodAt,halves_image]

/-- Any orbit condition on the noncompact labels is unaffected by shrinking
the compact signed block to its permutation subgroup. -/
theorem data_orbit (k : ℕ) (x y : Assignment T A) :
    (∃ g : Normal T A k, g • x = y) ↔
    ∃ g : RealWeyl T A (Fin k) (Fin 0), g • x = y :=
  ⟨fun ⟨g,h⟩ ↦ ⟨expand g,h⟩,fun ⟨g,h⟩ ↦ ⟨(g.1.1,1),h⟩⟩

variable [Fintype T]

/-- The doubled axial roots and the single axial roots have the same
orientation. All compact sign changes are absent. -/
def imSign (T A : Type) [Fintype T] (k : ℕ) : Normal T A k →* ℂ :=
  (imaginaryChar T A k 0).comp expand

theorem imSign_eq (g : Normal T A k) :
    imSign T A k g = eta g.1.1 * ordinary true g.2 := by
  change imaginary (expand g) = _
  rw [imaginary_eq]
  change eta g.1.1 *
    (ordinary true g.2 * parity (permute g.2) * Wreath.factor true true (n := 0) 1) = _
  rw [parity_permute,map_one,mul_one,mul_one]

theorem imSign_sq (g : Normal T A k) : imSign T A k g * imSign T A k g = 1 := by
  rw [imSign_eq,mul_mul_mul_comm,ordinary_sq,mul_one,eta_apply,← prod_mul_distrib]
  simp [g.1.1.val.sq]

end BMSZ.Counting.CartanSp
