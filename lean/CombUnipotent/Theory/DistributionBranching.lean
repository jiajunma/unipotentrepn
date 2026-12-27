import CombUnipotent.Theory.DistributionProject
import CombUnipotent.Theory.PieceTotal

/-! # Read the constituent indicators from one or two actual characters -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace CharacterSpace
variable {G U V I : Type} [Group G] {X : CharacterSpace G}
    (b : X.Block I) (v : V ↪ I) (r : U → V → Prop) (x : U) (θ : X.test →ₗ[ℂ] ℂ)

def Branching : Prop :=
  ∃ w : I →₀ ℂ, θ = b.expand w ∧ ∀ i, w i = if ∃ y, r x y ∧ v y = i then 1 else 0

theorem atom {y : V} (e : θ = X.trace (b.π (v y))) (h : ∀ z, r x z ↔ z = y) :
    Branching b v r x θ := by
  refine ⟨Finsupp.single (v y) 1,by rw [b.single,one_smul,e],fun i ↦ ?_⟩
  simp only [Finsupp.single_apply,h,exists_eq_left,eq_comm (a := i)]

theorem pair {y z : V} (e : θ = X.trace (b.π (v z)) + X.trace (b.π (v y)))
    (h : ∀ t, r x t ↔ t = y ∨ t = z) (ne : z ≠ y) : Branching b v r x θ := by
  refine ⟨Finsupp.single (v z) 1 + Finsupp.single (v y) 1,?_,fun i ↦ ?_⟩
  · rw [map_add,b.single,b.single,one_smul,one_smul,e]
  have he : (∃ t, r x t ∧ v t = i) ↔ v y = i ∨ v z = i := by
    simp only [h,or_and_right,exists_or,exists_eq_left]
  have hn : v z ≠ v y := fun e ↦ ne (v.injective e)
  simp only [add_apply,Finsupp.single_apply,he,eq_comm (a := i)]
  by_cases hy : v y = i
  · subst i
    simp [hn]
  simp [hy]

end CharacterSpace

end BMSZ.Theory
