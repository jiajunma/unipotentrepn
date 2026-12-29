import CombUnipotent.AC.TensorSource

/-! # The source graph relation and the target moment on the graded tensor -/

noncomputable section

namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)
  (F : Layers V X)

open TensorSymbol Filtered.Natural

namespace TensorSymbol

omit [FiniteDimensional ℂ V] in
theorem difference {T : Layers V X} {i j k n : ℕ}
    (a : T.space i) (b : T.space j) (c : T.space k)
    (hi : i = n+1) (hj : j = n+1) (hk : k = n+1)
    (h : a.val - (b.val - c.val) ∈ T.space n) :
    T.term i a = T.term j b - T.term k c := by
  subst i j k
  rw [← map_sub]
  exact congr_term _ _ rfl rfl h

end TensorSymbol

namespace Model

theorem tensorSource_pair (u : Coordinate V) :
    ∀ p z, (Z.tensorSource_shift F u).graded ((Z.tensorRaising F).pair p z) =
      (Z.tensorRaising F).pair p (F.symbol u z) -
        (Z.tensorRaising F).pair (MvPolynomial.X (R := ℂ) u • p) z := by
  apply Fock.by_terms
  · simp
  · intro p q z hp hq
    simp only [map_add,LinearMap.add_apply,hp,hq,smul_add]
    abel
  · simp
  · intro p x y hx hy
    rw [map_add,map_add,hx,hy,map_add,map_add,map_add]
    abel
  intro d p m x
  let B := Z.tensorRaising F
  let t := raiseSlot (of_pullback α β Z.src) u p
  change (Z.tensorSource_shift F u).graded (B.pair p.val (F.term m x)) =
    B.pair p.val (F.symbol u (F.term m x)) - B.pair t.val (F.term m x)
  rw [← F.X_smul,← F.term_act,B.pair_term,B.pair_term,B.pair_term,
    (Z.tensorSource_shift F u).term]
  exact difference _ _ _ (n := d/2+m) (by omega) (by omega) (by omega)
    (Z.tensorSource_top F u p x)

theorem tensorSource_symbol (u : Coordinate V) (p : Pol ι) (z : F.Gr) :
    let E := TensorSymbol.equiv F (Z.tensorRaising F)
    (Z.tensorSource_shift F u).graded (E (p ⊗ₜ[ℂ] z)) =
      E (p ⊗ₜ[ℂ] (MvPolynomial.X (R := ℂ) u • z) -
        (MvPolynomial.X (R := ℂ) u • p) ⊗ₜ[ℂ] z) := by
  dsimp only
  rw [map_sub,F.X_smul]
  exact Z.tensorSource_pair F u p z

theorem tensorTarget_symbol (u : Coordinate W) (p : Pol ι) (z : F.Gr) :
    let E := TensorSymbol.equiv F (Z.tensorRaising F)
    (Z.tensorRaising F).layers.symbol u (E (p ⊗ₜ[ℂ] z)) =
      E ((MvPolynomial.X (R := ℂ) u • p) ⊗ₜ[ℂ] z) :=
  equiv_target _ _ _ _ _

/-- The same graph operator between two consecutive exterior offsets. -/
theorem tensorSource_delayed (h : ∀ x, ∃ n, x ∈ F.space n) (j : ℤ) (u : Coordinate V)
    (p : Pol ι) (z : F.Gr) :
    let E := TensorSymbol.equiv F (Z.tensorRaising F)
    let D := raising (Z.tensor_exhaustive F h) (Z.tensor_exhaustive F h)
      (Z.tensorSource_shift F u)
    Z.tensorSymbols F h j ((D.delayed j).gr
      ((Z.tensorSymbols F h (j+1)).symm (E (p ⊗ₜ[ℂ] z)))) =
      E (p ⊗ₜ[ℂ] (MvPolynomial.X (R := ℂ) u • z) -
        (MvPolynomial.X (R := ℂ) u • p) ⊗ₜ[ℂ] z) := by
  dsimp only [tensorSymbols,tensorLevels]
  erw [shift_symbol,LinearEquiv.apply_symm_apply]
  exact Z.tensorSource_symbol F u p z

end Model

end BMSZ.AC
