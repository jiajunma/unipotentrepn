import CombUnipotent.Theory.SiegelFrobeniusEmbedding

/-! # The normalized target and the compact characters tested by the family -/

noncomputable section

namespace BMSZ.Theory.SiegelFrobenius
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (i : Cases s xs)
open StarExact.IntegralTests

abbrev Space := ∀ j, (P.series j).X

def act (g : R.G) : Space P →L[ℂ] Space P := piAct (fun j a ↦ (P.series j).τ a) g

def value (j : Characters s) : Space P →L[ℂ] C(R.native.K,ℂ) :=
  (P.normalized j).compact.comp (ContinuousLinearMap.proj j)

theorem translate (j : Characters s) (y : Space P) (a : R.native.K) :
    value P j (act P a.val y) 1 = value P j y a :=
  (P.normalized j).translate (y j) a

structure Copy where
  map : F.space i →L[ℂ] Space P
  equivariant : ∀ g x, map (F.action i g x) = act P g (map x)
  injective : Function.Injective map
  j : Characters s
  detects : value P j (map (SiegelRankOne.vector F i)) 1 ≠ 0

theorem copy (h : Boundary P) : Nonempty (Copy P i) := by
  obtain ⟨j,e,he,_,hg,c,hc,hv⟩ := realizes P i h
  let a := ContinuousLinearMap.single ℂ (fun r ↦ (P.series r).X) j
  refine ⟨⟨a.comp e,?_,?_,j,?_⟩⟩
  · intro g x
    funext r
    change Pi.single (M := fun r ↦ (P.series r).X) j (e (F.action i g x)) r = (P.series r).τ g
      (Pi.single (M := fun r ↦ (P.series r).X) j (e x) r)
    by_cases hr : r = j
    · subst r
      rw [Pi.single_eq_same,Pi.single_eq_same,hg]
    rw [Pi.single_eq_of_ne hr,Pi.single_eq_of_ne hr,map_zero]
  · intro x y hxy
    apply he
    have h' := congrFun hxy j
    change Pi.single (M := fun r ↦ (P.series r).X) j (e x) j = Pi.single (M := fun r ↦ (P.series r).X) j (e y) j at h'
    rwa [Pi.single_eq_same,Pi.single_eq_same] at h'
  · change (P.normalized j).compact (Pi.single (M := fun r ↦ (P.series r).X) j (e (SiegelRankOne.vector F i)) j) 1 ≠ 0
    rw [Pi.single_eq_same,hv,map_one,one_mul]
    exact hc

end BMSZ.Theory.SiegelFrobenius
