import CombUnipotent.Cartans.RealMatrixOrderedParity

/-! # A full character family on a real Cartan compatible with the chosen top wedge -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines
open CartanB.Langlands (Axis N)
open CartanD.Langlands
variable {t s r n : ℕ} {A B G : Type}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {H K : Subgroup (V ≃ₗ[ℂ] V)} [DecidableEq A] [Fintype A]

variable {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

open BMSZ.Orbit.Orientation (top unit_sign)

structure Volume (C : ClassicalSpace V) (n : ℕ) where
  b : Basis (Fin (2*n)) ℂ V
  unit : top (BMSZ.Orbit.Orientation.gram C b) = 1

def flagBasis (a : Place C H t s r A) (o : Axis t s r A ≃ Fin n)
    (q : SignedPerm (Merged t s r A)) : Basis (Fin (2*n)) ℂ V :=
  ((Pi.basisFun ℂ _).map a.P.map.symm).reindex (lines o q).symm

theorem flag_basis (a : Place C H t s r A) (o : Axis t s r A ≃ Fin n)
    (q : SignedPerm (Merged t s r A)) : ⇑(flagBasis a o q) = flag a o q := by
  funext i
  simp [flagBasis,flag,letter]

def volume (a : Place C H t s r A) (o : Axis t s r A ≃ Fin n) : Volume C n where
  b := flagBasis a o 1
  unit := by rw [flag_basis]; exact flag_normalized _ _ _

structure Marked (ω : Volume C n) (e : B ⊕ G ≃ Merged t s r A)
    (o : Axis t s r A ≃ Fin n) where
  group : Subgroup (V ≃ₗ[ℂ] V)
  place : Place C group t s r A
  param : Parameter e o
  oriented : compatible place o param.chart ω.b

variable {ω : Volume C n}

theorem Marked.isCartan [FiniteDimensional ℂ V] (m : Marked ω e o) :
    IsCartan C m.group :=
  (evenData t s r A).of_realization (even_rank _ _ _ _).le
    (maximal_even _ _ _ _) (position_iff.mpr ⟨m.place⟩)

theorem realize_oriented [FiniteDimensional ℂ V] (he : C.ε = 1) (hd : C.d = 1)
    (a : Place C H t s r A) (ω : Volume C n) (x : Parameter e o) :
    ∃ m : Marked ω e o, m.param = x := by
  rcases unit_sign ω.b ω.unit (flag_normalized a o x.chart) with h|h
  · exact ⟨⟨H,a,x,(compatible_iff _ _ _ _).mpr h⟩,rfl⟩
  · have hn : 0 < finrank ℂ V := by
      by_contra! hz
      have ht : Subsingleton V := finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
      rw [show flag a o x.chart = ⇑ω.b from Subsingleton.elim _ _,ω.b.det_self] at h
      norm_num at h
    obtain ⟨g,hg,_,hg'⟩ := C.real_reflection he hd hn
    refine ⟨⟨moved g.val H,a.move hg,x,?_⟩,rfl⟩
    rw [compatible_iff,flag_move,ω.b.det_comp,hg',h,neg_mul_neg,one_mul]

end BMSZ.Counting.RealMatrix.TypeDModel
