import CombUnipotent.Cartans.RepresentativeIff

/-! # Changes of Cartan coordinates preserving actual stabilizer lines -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open Orbit Symbols Continuation
open scoped Classical

variable {G H K Z : Type} [Group G] [Group H] [Group K]
  {j : G → H} {k : H → K} {U : Z → Row G} {R : Row H} {S : Row K}

/-- An ambient group identification and a change of representative in
one homogeneous space. The two comparisons on the inducing subgroups
are required at the actual elements, before taking any character. -/
structure RowChange (k : H → K) (R : Row H) (S : Row K) where
  ambient : R.W ≃* S.W
  integral (g : H) : ambient (R.incl g) = S.incl (k g)
  base : S.W
  small : R.line.K ≃ S.line.K
  square (x : R.line.K) : base * S.line.incl (small x) = ambient (R.line.incl x) * base
  sign (x : R.line.K) : S.line.sign (small x) = R.line.sign x

namespace RowChange
variable (E : RowChange k R S)

def chart : R.line.Chart S.line where
  map := E.ambient.toMonoidHom
  base := E.base
  lift := E.small
  square := E.square
  full v y h := by
    obtain ⟨x,rfl⟩ := E.small.surjective y
    exact ⟨x,E.ambient.injective (mul_right_cancel ((E.square x).symm.trans h))⟩
  signs := E.sign

def one : DoubleCosets k (fun _ : Unit ↦ R) S where
  chart _ := E.chart
  square _ := E.integral
  apart _ _ _ _ _ _ := Subsingleton.elim _ _
  cover w := by
    refine ⟨(),E.ambient.symm (w * E.base⁻¹),1,?_⟩
    change E.ambient (E.ambient.symm _) * E.base * S.line.incl 1 = _
    rw [MulEquiv.apply_symm_apply,map_one,mul_one,inv_mul_cancel_right]

def through {A : Type} [Group A] {L : Line A} (C : L.Chart R.line) :
    L.Chart S.line where
  map := E.ambient.toMonoidHom.comp C.map
  base := E.ambient C.base * E.base
  lift x := E.small (C.lift x)
  square x := by
    change E.ambient C.base * E.base * _ = E.ambient _ * (E.ambient C.base * E.base)
    rw [mul_assoc,E.square,← mul_assoc,← map_mul,C.square,map_mul,mul_assoc]
  full v y h := by
    obtain ⟨x,rfl⟩ := E.small.surjective y
    change E.ambient C.base * E.base * S.line.incl (E.small x) =
      E.ambient (C.map v) * (E.ambient C.base * E.base) at h
    rw [mul_assoc,E.square,← mul_assoc,← mul_assoc,← map_mul,← map_mul] at h
    exact C.full v x (E.ambient.injective (mul_right_cancel h))
  signs x := (E.sign _).trans (C.signs x)

def after (D : DoubleCosets j U R) : DoubleCosets (k ∘ j) U S where
  chart z := E.through (D.chart z)
  square z g := (congrArg E.ambient (D.square z g)).trans (E.integral _)
  apart z t u v x h := by
    obtain ⟨y,rfl⟩ := E.small.surjective x
    change E.ambient ((D.chart z).map u) * (E.ambient (D.chart z).base * E.base) *
        S.line.incl (E.small y) =
      E.ambient ((D.chart t).map v) * (E.ambient (D.chart t).base * E.base) at h
    rw [← mul_assoc,mul_assoc _ E.base,E.square,← mul_assoc,
      ← mul_assoc,← map_mul,← map_mul,← map_mul] at h
    exact D.apart _ _ _ _ _ (E.ambient.injective (mul_right_cancel h))
  cover w := by
    obtain ⟨z,u,x,h⟩ := D.cover (E.ambient.symm (w * E.base⁻¹))
    refine ⟨z,u,E.small x,?_⟩
    change E.ambient ((D.chart z).map u) * (E.ambient (D.chart z).base * E.base) *
      S.line.incl (E.small x) = _
    rw [← mul_assoc,mul_assoc _ E.base,E.square,← mul_assoc,← map_mul,← map_mul,h,
      MulEquiv.apply_symm_apply,inv_mul_cancel_right]

end RowChange

end BMSZ.Counting.Cartans
