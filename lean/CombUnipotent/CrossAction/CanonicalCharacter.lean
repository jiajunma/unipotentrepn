import CombUnipotent.CrossAction.CanonicalMoves

/-! # Specialize the normalized column at minus one to recover the signed character formula -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

variable {A B C V W X : Type} [Fintype A] [Fintype B] [Fintype C]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] {b : Table A} {g : Table B} {t : Table C}
    {s s' : Basis A ℂ V} {r r' : Basis B ℂ W} {p p' : Basis C ℂ X}

/-- The normalization sends the length correction to the sign and
the polynomial variable q to one. -/
def signed : Ring →+* ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1)

theorem signed_term (m : ℤ) (n d : ℕ) :
    signed (LaurentPolynomial.C m * LaurentPolynomial.T ((2*n : ℤ) - d)) =
      m * (-1 : ℂ)^d := by
  rw [signed,LaurentPolynomial.eval₂_C_mul_T,Int.coe_castRingHom,zpow_sub,
    zpow_mul,show (-1 : ℂˣ)^(2 : ℤ) = 1 by norm_num,one_zpow,zpow_natCast]
  simp [← inv_pow]

theorem signed_sum (m : ℕ →₀ ℤ) (d : ℕ) :
    signed (m.sum (fun n a ↦ LaurentPolynomial.C a *
      LaurentPolynomial.T ((2*n : ℤ) - d))) =
    (m.sum (fun _ a ↦ (a : ℂ))) * (-1 : ℂ)^d := by
  simp only [Finsupp.sum,map_sum,signed_term,sum_mul]

/-- Classical input for a single group. No comparison between the
three groups is required here. -/
structure Realizes (b : Table A) (s s' : Basis A ℂ V) : Prop where
  involutive : Function.Involutive b.bar
  character : ∀ i j, s.repr (s' i) j = signed (b.column i j)

theorem basal_column {m : A × B ↪ C} (hb : Realizes b s s') (hg : Realizes g r r')
    (ht : Realizes t p p') (h : Table.Preserves m (b.tensor g) t) (i : A × B) :
    Column (s.tensorProduct r) p m ((s'.tensorProduct r') i) (p' (m i)) := by
  rcases i with ⟨i,j⟩
  have hw := h.column (b.lift_pair g (b.lifts hb.involutive i)
      (g.lifts hg.involutive j)) (t.lifts ht.involutive (m (i,j)))
  constructor
  · rintro ⟨u,v⟩
    rw [ht.character,← hw,placed,Basis.tensorProduct_apply,Basis.tensorProduct_repr_tmul_apply,
      hb.character,hg.character]
    simp [pair,mul_comm]
  intro k hk
  rw [ht.character,← hw,off _ _ hk,map_zero]

end Canonical

end BMSZ.Counting.CrossAction
