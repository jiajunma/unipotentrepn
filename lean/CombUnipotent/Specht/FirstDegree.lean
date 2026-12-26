import CombUnipotent.Specht.Monomials

/-! # The b-invariant of Young subgroup signs and Specht modules -/

noncomputable section

namespace BMSZ.Counting.Labels
open Equiv SignedPerm Roots OAI.Saxl Finset
open scoped Classical
variable {P Q : YoungDiagram} {n m : ℕ}

open Representation

instance monFinite (n : ℕ) (d : ℤ) : Finite (Mon n d) := by
  have hb (a : Mon n d) (i : Fin n) : a.val i < d.toNat + 1 := by
    have h : (a.val i : ℤ) ≤ ∑ j, (a.val j : ℤ) :=
      single_le_sum (f := fun j ↦ (a.val j : ℤ)) (fun _ _ ↦ by omega) (mem_univ i)
    rw [a.prop] at h
    omega
  refine Finite.of_injective (fun a : Mon n d ↦ fun i ↦ (⟨a.val i,hb a i⟩ : Fin (d.toNat+1))) ?_
  exact fun a b he ↦ Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun he i))

def standard (t : Tableau n P) : Specht t := ⟨polytabloid t,mem_cyclic _ _⟩

theorem standard_ne (t : Tableau n P) : standard t ≠ 0 :=
  fun h ↦ polytabloid_ne_zero t (congrArg Subtype.val h)

theorem standard_sign (t : Tableau n P) (g : columnGroup t) :
    spechtRep t g.val (standard t) = signC g.val • standard t :=
  Subtype.ext (polytabloid_alternating t g)

def firstMap (t : Tableau n P) :
    (spechtRep t).IntertwiningMap (polynomial n (rowMoment P)) where
  toFun x := fromWords _ _ _ x.val
  map_add' x y := map_add (fromWords _ _ _) x.val y.val
  map_smul' c x := map_smul (fromWords _ _ _) c x.val
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun ((fromWords n (P.colLen 0) (rowMoment P)).isIntertwining' g) x.val

theorem first_nonzero (t : Tableau n P) : firstMap t (standard t) ≠ 0 :=
  fun e ↦ one_ne_zero ((first_coeff t).symm.trans (congrFun e (firstMon t)))

theorem sends_sign (t : Tableau n P) {d : ℤ}
    (F : (spechtRep t).IntertwiningMap (polynomial n d)) (g : columnGroup t) :
    polynomial n d g.val (F (standard t)) = signC g.val • F (standard t) := by
  rw [← IntertwiningMap.isIntertwining (spechtRep t) (polynomial n d) F,standard_sign,map_smul]

def signDegrees (t : Tableau n P) : Set ℤ :=
  {d | ∃ f : Forms n d, f ≠ 0 ∧ ∀ g : columnGroup t, polynomial n d g.val f = signC g.val • f}

def degrees (t : Tableau n P) : Set ℤ :=
  {d | ∃ F : (spechtRep t).IntertwiningMap (polynomial n d), F ≠ 0}

theorem degrees_le (t : Tableau n P) : degrees t ⊆ signDegrees t := by
  rintro d ⟨F,hF⟩
  let := specht_irreducible t
  have hi := (IsIrreducible.injective_or_eq_zero F).resolve_right hF
  exact ⟨F (standard t),fun h ↦ standard_ne t (hi (h.trans (map_zero F).symm)),sends_sign t F⟩

theorem sign_first (t : Tableau n P) : IsLeast (signDegrees t) (rowMoment P) := by
  refine ⟨⟨_,first_nonzero t,sends_sign t (firstMap t)⟩,?_⟩
  rintro d ⟨f,hf,h⟩
  exact sign_degree t hf h

theorem specht_first (t : Tableau n P) : IsLeast (degrees t) (rowMoment P) := by
  refine ⟨⟨firstMap t,fun h ↦ first_nonzero t (by rw [h]; rfl)⟩,?_⟩
  exact fun _ hd ↦ (sign_first t).2 (degrees_le t hd)

/-- Macdonald's truncated induction in (7.7) retains precisely
the constituents with the same least polynomial degree as the sign. -/
def sameDegree (t : Tableau n P) (u : Tableau n Q) :=
  ∃ d, IsLeast (signDegrees t) d ∧ IsLeast (degrees u) d

theorem sameDegree_iff (t : Tableau n P) (u : Tableau n Q) :
    sameDegree t u ↔ rowMoment Q = rowMoment P := by
  constructor
  · rintro ⟨d,ht,hu⟩
    exact ((specht_first u).unique hu).trans (ht.unique (sign_first t))
  · intro he
    exact ⟨_,sign_first t,he ▸ specht_first u⟩

theorem macdonald (t : Tableau n P) (u : Tableau n Q) :
    (if sameDegree t u then colMult t u else 0) = if Q = P then 1 else 0 := by
  simp only [sameDegree_iff]
  exact truncated_sign t u

end BMSZ.Counting.Labels
