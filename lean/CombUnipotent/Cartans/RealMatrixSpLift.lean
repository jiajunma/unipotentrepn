import CombUnipotent.Cartans.RealMatrixSpSeedLift
import CombUnipotent.Cartans.RealMatrixSpCounts

/-! # The exact image of the real normalizer on the weight lines -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

open Module.End Regular Change
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {N : Subgroup (W ≃ₗ[ℂ] W)}

namespace Chart
variable (B : Chart t s r A) (e : Perm (LinesOf t s r A))

theorem real_at (p : Allowed B.data e) (x : LinesOf t s r A) :
    B.RealAt e x := by
  have hp {i : Axes t s r A} {b : Bool} (h : B.RealAt e (i,b)) : B.RealAt e (i,!b) := by
    have he : B.data.pair (i,b) = (i,!b) := rfl
    rw [← he]
    exact p.j_pair (B.scalar_pair e p) _ h
  have hb (a : Fin t) : B.RealAt e (inl (a,true),true) := by
    have hh : B.data.bar (inl (a,false),false) = (inl (a,true),true) := by
      change Lines.bar t s r A (inl (a,false),false) = _
      norm_num [Lines.bar,onLines_apply,realAction,complexPair]
    rw [← hh]
    exact p.j_bar _ (B.real_complex e a)
  rcases x with ⟨⟨a,_|_⟩|(j|u),_|_⟩
  · exact B.real_complex e a
  · exact hp (B.real_complex e a)
  · exact hp (hb a)
  · exact hb a
  · exact B.real_compact e p j
  · exact hp (B.real_compact e p j)
  · exact B.real_split e p u
  · exact hp (B.real_split e p u)

theorem lift (p : Allowed B.data e) : Lift B.data e (B.scalar e) where
  unit := B.scalar_unit e
  pair := p.pair
  bar := p.bar
  k i := by rw [B.scalar_pair e p,← mul_assoc,← mul_assoc,B.data.k_sq,one_mul]
  j := B.real_at e p

theorem normalizer [Fintype A] [DecidableEq A] :
    (∃ (f : Vec (LinesOf t s r A) ≃ₗ[ℂ] Vec (LinesOf t s r A)), ∃ c,
      RealMap B.data B.data f ∧ lineMap f e c) ↔ Allowed B.data e := by
  constructor
  · rintro ⟨_,_,hf,hc⟩
    exact hf.allowed hc
  · intro p
    exact ⟨_,_,(B.lift e p).realMap,(B.lift e p).lines⟩

end Chart

end BMSZ.Counting.RealMatrix.Standard
