import CombUnipotent.Specht.OrbitLayouts

/-! # The signature constraints of Proposition 8.2 in terms of the inducing parameters -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open Source Pieri Orbit
variable {P Q : YoungDiagram} {γ : RootType}

def pairLengths : (m : Layout) → m.Size → ℕ × ℕ
  | .same _, k => k
  | _, _ => (0,0)

/-- The column parameters are (s,r) if the two signed factors
are present. The first signature coordinate uses r. -/
def classicalSign (γ : RootType) (k : Sizes (columns γ) (rows γ)) : Signs :=
  let d := 2 * k.1 + (rows γ).amount k.2.2
  let sr := pairLengths (columns γ) k.2.1
  if γ = .C ∨ γ = .M then
    let n := (inducing (columns γ) (rows γ) k).rank
    (n,n)
  else
    (d + 2*sr.2 + (if γ = .Bplus then 1 else 0),
     d + 2*sr.1 + (if γ = .Bminus then 1 else 0))

theorem sign_classical (w : Tables (columns γ) (rows γ) P Q) :
    classicalSign γ (sizes w) = signature (ordinaryTables γ P Q w) := by
  let u := ordinaryTables γ P Q w
  by_cases h : γ = .C ∨ γ = .M
  · have ht := good_CM u h
    simp only [classicalSign,ite_eq_left h,sizes_rank]
    exact (congrArg (fun a ↦ (a,a)) ht.1.symm).trans ht.2.symm
  · have he : (rows γ).amount (sizes w).2.2 = u.amount .c + u.amount .d := (rowsOf w).profile
    have hf : pairLengths (columns γ) (sizes w).2.1 = (u.amount .s,u.amount .r) := by
      cases γ <;> first | rfl | simp at h
    change classicalSign γ (sizes w) = signature u
    have ht : (sizes w).1 = u.left.dot.card := rfl
    simp only [classicalSign,ite_eq_right h,he,hf,ht,signature,u.dots,add_assoc]

def signStarC (k : Sizes (.same true) .absent) : Signs :=
  (2*(k.1+k.2.1.2),2*(k.1+k.2.1.1))

def signStarD (k : Sizes (.across false) .absent) : Signs :=
  let n := 2*k.1 + k.2.1
  (n,n)

theorem sign_starC (w : Tables (.same true) .absent P Q) :
    signStarC (sizes w) = Pieri.signC (symplecticTables P Q w) :=
  (good_Cstar (symplecticTables P Q w)).symm

theorem sign_starD (w : Tables (.across false) .absent P Q) :
    signStarD (sizes w) = signD (orthogonalTables P Q w) := by
  have ht := sizes_rank w
  rw [inducing_rank] at ht
  exact congrArg (fun a ↦ (a,a)) ht

abbrev OrderedAt (γ : RootType) (P Q : YoungDiagram) (z : Signs) :=
  {x : Indices (columns γ) (rows γ) P Q // classicalSign γ x.1 = z}

def orderedPaths (γ : RootType) (P Q : YoungDiagram) (z : Signs) :
    OrderedAt γ P Q z ≃ {w : Ordinary γ P Q // signature w = z} :=
  ((termsEquiv _ _ _ _).trans (ordinaryTables γ P Q)).subtypeEquiv fun x ↦ by
    have he := sign_classical (γ := γ) (termsEquiv _ _ _ _ x)
    rw [terms_sizes] at he
    exact iff_of_eq (congrArg (· = z) he)

end BMSZ.Counting.Wreath
