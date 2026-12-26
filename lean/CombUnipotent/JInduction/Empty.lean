import CombUnipotent.JInduction.Induce

/-! # The identity on a split branch when the good factor has rank zero -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open DualPart Orbit Symbols Paired
variable {p q : Weyl.Pair} {I J : Type} [Fintype I] [Fintype J] {l r : Bool}

namespace Input

variable (A : Input p l) (B : Input q r)

theorem no_letters (hq : q = (⊥,⊥)) : IsEmpty B.K := by
  rw [← Fintype.card_eq_zero_iff, B.card, hq]
  exact show (⊥ : YoungDiagram).card + (⊥ : YoungDiagram).card = 0 by
    rw [(Symbols.empty_card _).mpr rfl, add_zero]

theorem no_element (hq : q = (⊥,⊥)) (g : B.G) : g = 1 := by
  have := B.no_letters hq
  exact B.inj (SignedPerm.ext (Equiv.ext fun i ↦ isEmptyElim i) (funext fun i ↦ isEmptyElim i))

theorem b_empty (hq : q = (⊥,⊥)) : b q = 0 := by
  have hm : moment ⊥ = 0 := by rw [row_moment (Symbols.empty_col 0).le]; simp
  rw [hq, b, hm, (Symbols.empty_card _).mpr rfl]

theorem trivial_character (hq : q = (⊥,⊥)) (g : B.G) : B.action.character g = 1 := by
  have := B.no_letters hq
  have h0 : occurrence B.incl B.action 0 = 1 := (b_empty hq) ▸ B.first.at_degree
  have he := congrArg (Nat.cast (R := ℂ)) h0
  rw [occurrence_avg, Nat.cast_one] at he
  let := Fintype.ofFinite B.G
  have hi (x : B.G) : x⁻¹ = g := (B.no_element hq x⁻¹).trans (B.no_element hq g).symm
  simpa only [empty_poly, ite_true, hi, one_mul, mean_eq, sum_const, card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, inv_mul_cancel_left₀ (complex_card_ne_zero B.G)] using he

theorem drop_empty (hq : q = (⊥,⊥)) :
    let := B.no_letters hq
    (rename (sumEmpty A.K B.K)).comp (A.intoSigned B) =
      A.incl.comp (MonoidHom.fst A.G B.G) := by
  let := B.no_letters hq
  let e := sumEmpty A.K B.K
  apply MonoidHom.ext
  rintro ⟨g,h⟩
  change rename e (Roots.blocks (A.incl g,B.incl h)) = A.incl g
  refine SignedPerm.ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    obtain ⟨i|j,rfl⟩ := e.surjective k
  all_goals first | exact isEmptyElim j | rw [rename_perm]; rfl | rw [rename_sign]; rfl

theorem identity_j (hq : q = (⊥,⊥)) :
    IsJ (MonoidHom.fst A.G B.G) A.incl (A.jointAction B) A.action (b p + b q) := by
  have he := b_empty hq
  have hs : (A.jointAction B).IsIrreducible := product_simple _ _ A.simple B.simple
  refine ⟨?_, A.inj, hs, A.simple, ?_, ?_, ?_⟩
  · exact fun x y h ↦ Prod.ext h ((B.no_element hq x.2).trans (B.no_element hq y.2).symm)
  · let := B.no_letters hq
    intro d hd
    rw [← A.drop_empty B hq, occurrence_rename]
    exact (A.first.product_first B.first) d hd
  · rw [he, add_zero]
    exact A.first
  · have hc : Representation.character (A.action.comp (MonoidHom.fst A.G B.G)) =
        (A.jointAction B).character := by
      funext x
      rw [jointAction, product_char, B.trivial_character hq, mul_one]
      rfl
    rw [hom_same_char _ _ _ hc]
    exact IsIrreducible.finrank_intertwiningMap_self _

end Input

end BMSZ.Counting.JInduction
