import CombUnipotent.Analysis.NativeRallisPlane
import CombUnipotent.Analysis.SymplecticFixed

/-!
# Test coordinates in the corrected proof of JAMS 7.10

Evaluation on a basis of the split plane intertwines pullback with the diagonal
matrix action. In the quaternionic case the second half of the complex basis is
determined by the first half, including when the source has dimension zero.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
open Theory Theory.GoodIntegral Theory.SiegelSeed Orbit Module
open Symplectic Symplectic.Two Heisenberg ClassicalSpace CompactFrame
open OscillatorChoice.Rallis OscillatorChoice.Rallis.Orbital

variable {S A U R : ClassicalGroup} {l m n k κ r : ℕ}
  {d : Diagram S A U R l m n} {D : Frame R.space} {c : K n}
  (a : SiegelDistribution.Aligned D d.D₀.howe d.D₀.basis c)
  (h : Appears S.sig A.sig U.sig k κ)

private def evaluate (d : Diagram S A U R l m n) (c : K n)
    (e : ClassicalSpace.Coord r →ₗ[ℂ] D.X) : Analysis.Coord n →ₗ[ℝ] (Fin r → S.V) where
  toFun x i := column d c x (e (Pi.single i 1))
  map_add' x y := by funext i; rw [map_add]; rfl
  map_smul' b x := by funext i; rw [map_smul]; rfl

private theorem evaluate_ext (e : ClassicalSpace.Coord r →ₗ[ℂ] D.X)
    {x y : Analysis.Coord n} (he : evaluate d c e x = evaluate d c e y)
    (v : ClassicalSpace.Coord r) : column d c x (e v) = column d c y (e v) := by
  have hf : (column d c x).comp (D.X.subtype.comp e) =
      (column d c y).comp (D.X.subtype.comp e) :=
    (Pi.basisFun ℂ (Fin r)).ext fun i ↦ by rw [Pi.basisFun_apply]; exact congrFun he i
  exact LinearMap.congr_fun hf v

include a h in
/-- In the quaternionic rows only ṗ/2 vectors are free. -/
theorem quaternionic_test (hq : quaternionic S.sig.kind) :
    ∃ f : Analysis.Coord n ≃ₗ[ℝ] (Fin (R.sig.p / 2) → S.V),
      ∀ g : S.G, ∀ x i, f (Orbital.matrix a g x) i = (rep S g⁻¹).val (f x i) := by
  let r := R.sig.p / 2
  let C := quaternionicOrthogonal r
  have hr : R.sig.p = 2 * r := (d.quaternionic_columns h hq).2
  have hj := d.plane_square D
  rw [hq] at hj
  obtain ⟨e,he⟩ := (JSquare.of_classical (C := C) (q := true) (one_mul _)).equiv hj
    (by rw [plane_rank D,finrank_prod,finrank_pi,Fintype.card_fin]; omega)
  let b := e.toLinearMap.comp (LinearMap.inl ℂ _ _)
  let u := evaluate d c b
  have hi : Function.Injective u := by
    intro x y hxy
    have h₁ (z : ClassicalSpace.Coord r) : column d c x (e (z,0)) = column d c y (e (z,0)) :=
      evaluate_ext b hxy z
    have h₂ (z : ClassicalSpace.Coord r) : column d c x (e (0,z)) = column d c y (e (0,z)) := by
      have hjz : D.J (e (-star z,0)) = e (0,z) := by
        refine (he _).trans (congrArg e ?_)
        change (star (0 : ClassicalSpace.Coord r),-star (-star z)) = _
        simp
      rw [← hjz,← column_real,← column_real,h₁]
    apply position_ext a
    intro v
    obtain ⟨⟨z,w⟩,rfl⟩ := e.surjective v
    rw [show (z,w) = (z,0) + (0,w) by simp,map_add,Submodule.coe_add,map_add,map_add,h₁,h₂]
  have hd : finrank ℝ (Analysis.Coord n) = finrank ℝ (Fin r → S.V) := by
    rw [finrank_pi,Fintype.card_fin,position_dimension a,finrank_pi_fintype]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      ← finrank_mul_finrank ℝ ℂ S.V,Complex.finrank_real_complex,S.rank]
    exact (congrArg (· * S.sig.dim) hr).trans (by ring)
  refine ⟨LinearEquiv.ofBijective u
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩,?_⟩
  exact fun g x i ↦ inverse_column a g x (b (Pi.single i 1))

include a in
/-- In the real rows all ṗ columns are independent real vectors. -/
theorem real_test (hq : quaternionic S.sig.kind = false) :
    ∃ f : Analysis.Coord n ≃ₗ[ℝ] (Fin R.sig.p → Fixed.space S.space),
      ∀ g : S.G, ∀ x i, (f (Orbital.matrix a g x) i).val = (rep S g⁻¹).val (f x i) := by
  let C := compactOrthogonal R.sig.p
  have hj := d.plane_square D
  rw [hq] at hj
  obtain ⟨e,he⟩ := (JSquare.of_classical (C := C) (q := false) (one_mul _)).equiv hj
    (by rw [plane_rank D,finrank_pi,Fintype.card_fin])
  have hm (x : Analysis.Coord n) (i : Fin R.sig.p) :
      evaluate d c e.toLinearMap x i ∈ Fixed.space S.space := by
    have hs : D.J (e (Pi.single i 1)) = e (Pi.single i 1) := by
      refine (he _).trans (congrArg e ?_)
      change star (Pi.single i 1 : ClassicalSpace.Coord R.sig.p) = _
      ext j
      by_cases hj : j = i <;> simp [hj]
    change S.space.J (column d c x (e (Pi.single i 1))) = _
    rw [column_real,hs]
    rfl
  let u : Analysis.Coord n →ₗ[ℝ] (Fin R.sig.p → Fixed.space S.space) :=
    { toFun := fun x i ↦ ⟨_,hm x i⟩
      map_add' := fun x y ↦ funext fun i ↦ Subtype.ext
        (congrFun (map_add (evaluate d c e.toLinearMap) x y) i)
      map_smul' := fun b x ↦ funext fun i ↦ Subtype.ext
        (congrFun (map_smul (evaluate d c e.toLinearMap) b x) i) }
  have hi : Function.Injective u := by
    intro x y hxy
    apply position_ext a
    intro v
    obtain ⟨z,rfl⟩ := e.surjective v
    exact evaluate_ext e.toLinearMap (funext fun i ↦ congrArg Subtype.val (congrFun hxy i)) z
  have hs : S.space.ε * S.space.d = 1 := by
    simpa [hq] using (matched_row S.native.matched).square
  have hd : finrank ℝ (Analysis.Coord n) =
      finrank ℝ (Fin R.sig.p → Fixed.space S.space) := by
    rw [finrank_pi,Fintype.card_fin,position_dimension a,finrank_pi_fintype]
    simp [Fixed.rank hs,S.rank]
  refine ⟨LinearEquiv.ofBijective u
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩,?_⟩
  exact fun g x i ↦ inverse_column a g x (e (Pi.single i 1))

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
