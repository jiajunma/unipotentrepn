import CombUnipotent.Homogeneous.OrthogonalRecovery

/-! # The exceptional dual shape in (3.10) on ordinary extended paintings -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {xs ys : DualPart}
  {b k : Analysis.Kind} {x : ℕ}

open Orbit.MYD _root_.ILS InductionStep _root_.ACResult

variable {p : Paint xs} {t : Paint (x :: xs)}

open Counting Construction DualPart

variable (hb : Realizes C b) (hi : OrbitInput xs (Counting.root b))
  (hk : p.kind = b) (hs : C.gradingSignature = p.sign)
  {e : Fin 2} (he : e.val < twists xs b)

open _root_.Quaternionic
variable {τ : PBP} {w : PPSet} (hτ : OrbitInput xs τ.γ) (ht : (τ,w) ∈ extended xs τ.γ)

theorem projected_descent (xs : DualPart) (γ : RootType) :
    orbitDescent xs (Counting.root (ordinary γ)) = orbitDescent xs γ := by
  cases xs <;> cases γ <;> rfl

theorem single_painting_domain : extended [1] .C = extended [] .C := by
  have hp : primitivePairs [1] .C = primitivePairs [] .C := by
    simp [primitivePairs,DualPart.regular,Finset.range_one,DualPart.row,RootType.pairStart,
      List.getD]
  have hs : shapes [1] .C ∅ = shapes [] .C ∅ := by
    simp [shapes,DualPart.regular,rawColumns,DualPart.paired,DualPart.pairHeights,
      oddRows,RootType.pairStart]
  simp only [extended,atSelection,selectionList,hp,hs]

include hτ in
theorem descended_valid :
    OrbitInput (orbitDescent xs (Counting.root (ordinary τ.γ))) τ.descended.γ := by
  rw [projected_descent]
  exact (descent_labels (Ordinary.descent_type τ.isDescent_descended)).2.2 hτ.descent

theorem root_of_d_lift {γ : RootType} (h : RootType.IsLiftFrom .D γ) : γ = .C := by
  cases γ <;> simp [RootType.IsLiftFrom,RootType.dualDescent] at h ⊢

include hτ ht in
theorem descended_member :
    (τ.descended,w.descend τ.γ) ∈
      extended (orbitDescent xs (Counting.root (ordinary τ.γ))) τ.descended.γ := by
  have hd := descend_mem_extended ht τ.isDescent_descended
  rw [hτ.regular] at hd
  rw [projected_descent]
  cases xs with
  | cons x xs => exact hd
  | nil =>
    have hl := Ordinary.descent_type τ.isDescent_descended
    cases he : τ.γ <;> rw [he] at hd hl <;> try exact hd
    have hc := root_of_d_lift hl
    rw [hc] at hd ⊢
    rw [orbitDescent,single_painting_domain]
    exact hd

end BMSZ.Homogeneous
