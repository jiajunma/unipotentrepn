import CombUnipotent.Specht.PermFactors

/-! # A partial character average for horizontal and vertical strips -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm OAI.Saxl
variable {a z n : ℕ} (e : Fin a ⊕ Fin z ≃ Fin n) (col : Bool)
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ (Perm (Fin a)) V) (ρ : Representation ℂ (Perm (Fin n)) W)

def strip (col : Bool) (P Q : YoungDiagram) : ℕ :=
  if col then Pieri.colDim P Q else Pieri.rowDim P Q

theorem ordinary_sq (x : Perm (Fin a)) : ordinary col x * ordinary col x = 1 := by
  cases col
  · exact one_mul _
  · exact signC_mul_self _

theorem twist_trivial {G : Type} [Group G] (τ : Representation ℂ G V) :
    twist 1 τ = τ := by
  refine MonoidHom.ext fun g ↦ ?_
  exact one_smul ℂ (τ g)

theorem ordinary_false : ordinary (n := a) false = 1 := rfl

theorem strip_dim (p : Nat.Partition a) (q : Nat.Partition n) :
    finrank ℂ (Pieri.rowSpace (retained e)
      (twist (ordinary col) (young p)) (twist (ordinary col) (young q))) =
      strip col (partitionDiagram p) (partitionDiagram q) := by
  cases col
  · simp only [ordinary_false,Bool.false_eq_true,ite_false,strip,Pieri.row_dim]
    erw [twist_trivial (young p),twist_trivial (young q)]
    exact Pieri.row_pieri (retained e) (partitionTableau p) (partitionTableau q)
  · simp only [strip,ite_true,Pieri.column_dim]
    exact Pieri.column_pieri (retained e) (partitionTableau p) (partitionTableau q)

def partialChar : classFunctions a := by
  refine ⟨fun p ↦ mean (fun h ↦ ρ.character (permBlock e (p,h)) * ordinary col h),?_⟩
  intro g h he
  obtain ⟨k,rfl⟩ := isConj_iff.mp (isConj_of_permPartition_eq he)
  refine congrArg mean (funext fun x ↦ ?_)
  rw [show (k*g*k⁻¹,x) = (k,1) * (g,x) * (k,1)⁻¹ from by simp,
    map_mul,map_mul,map_inv,char_conj]

theorem mean_right {G : Type} [Finite G] (c : ℂ) (f : G → ℂ) :
    mean (fun g ↦ f g * c) = mean f * c := by
  simpa only [mul_comm c] using mean_mul c f


theorem strip_factor (p : Perm (Fin a)) (h : Perm (Fin z)) :
    (twist (ordinary col) ρ).character (permBlock e (p,h)) *
      (twist (ordinary col) σ).character p⁻¹ =
    ρ.character (permBlock e (p,h)) * ordinary col h * σ.character p⁻¹ := by
  rw [char_twist,char_twist,ordinary_pair,ordinary_inv]
  calc
    _ = ordinary col p * ordinary col p *
        (ρ.character (permBlock e (p,h)) * ordinary col h * σ.character p⁻¹) := by ring
    _ = _ := by rw [ordinary_sq,one_mul]

theorem partial_coeff (p : Nat.Partition a) (q : Nat.Partition n) :
    charFunctional (spechtCharacter p).val (partialChar e col (young q)).val =
    (strip col (partitionDiagram p) (partitionDiagram q) : ℂ) := by
  rw [← strip_dim e col p q,(retainedHom _ _ _).finrank_eq,hom_symm,mean_hom,mean_prod]
  change _ = mean fun g ↦ mean fun h ↦
    (twist (ordinary col) (young q)).character (permBlock e (g,h)) *
    (twist (ordinary col) (young p)).character g⁻¹
  simp_rw [strip_factor,mean_right]
  rw [mean_eq]
  rfl

theorem strip_average (q : Nat.Partition n) (g : Perm (Fin a)) :
    mean (fun h ↦ (young q).character (permBlock e (g,h)) * ordinary col h) =
    ∑ p : Nat.Partition a, (strip col (partitionDiagram p) (partitionDiagram q) : ℂ) *
      (young p).character g := by
  simp_rw [← partial_coeff e]
  exact (young_expansion (partialChar e col (young q)) g).symm

end BMSZ.Counting.Wreath
