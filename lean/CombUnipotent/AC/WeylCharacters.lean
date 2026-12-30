import CombUnipotent.AC.ReesGeneration
import CombUnipotent.Howe.WeylMultiply

/-! # Characters of the actual Weyl Rees fibre

Only the leading word is measured. The character is determined by the
linear symbols, and the same vector evaluates the normalized commutator
in every degree.
-/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module Howe Saturation.Rees
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E} (a : CCR B D)

abbrev weylLetters : Submodule ℂ D := 1 ⊔ LinearMap.range a.gen

abbrev weylPieces := words (weylLetters a)

theorem weyl_unit : 1 ≤ weylLetters a := le_sup_left

theorem weyl_mono : Monotone (weylPieces a) := increasing _ (weyl_unit a)

theorem weyl_bracket : ∀ x ∈ weylLetters a, ∀ y ∈ weylLetters a,
    x*y-y*x ∈ weylLetters a := by
  have e (c : ℂ) (x y : D) :
      (algebraMap ℂ D c + x)*y - y*(algebraMap ℂ D c + x) = x*y-y*x := by
    rw [add_mul,mul_add,Algebra.commutes,add_sub_add_left_eq_sub]
  intro x hx y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hu
  obtain ⟨d,rfl⟩ := Submodule.mem_one.mp hz
  obtain ⟨i,rfl⟩ := hv
  obtain ⟨j,rfl⟩ := hw
  rw [e,← neg_sub,e,neg_sub,a.relation]
  exact Submodule.smul_mem _ _ (Submodule.one_le.mp (weyl_unit a))

abbrev weylFibre := Reduction (weylPieces a) (weyl_mono a)

theorem weyl_comm : ∀ x y : weylFibre a, x*y = y*x :=
  commutative _ (weyl_unit a) (weyl_bracket a)

theorem weyl_finite [FiniteDimensional ℂ E] :
    letI := fibreRing _ (weyl_unit a) (weyl_bracket a)
    Algebra.FiniteType ℂ (weylFibre a) := by
  apply finite_type _ (weyl_unit a) (weyl_bracket a)
  refine Submodule.FG.sup ?_ (Submodule.fg_range _)
  rw [Submodule.one_eq_span]
  exact Submodule.fg_span_singleton _

def weylLinear : E →ₗ[ℂ] weylFibre a :=
  (symbol (weylPieces a) (weyl_mono a) 1).comp (a.gen.codRestrict _ a.letter)

variable [Nontrivial D] (χ : weylFibre a →ₐ[ℂ] ℂ)

/-- A common choice of vector on the generators works on every filtration piece. -/
theorem weyl_evaluation (f : E) (linear : ∀ y, χ (weylLinear a y) = B f y)
    (n : ℕ) (u : D) (hu : u ∈ a.piece n) :
    χ (symbol (weylPieces a) (weyl_mono a) n ⟨u,hu⟩) = a.symbol n u f := by
  induction n generalizing u with
  | zero =>
    obtain ⟨c,rfl⟩ := a.constant hu
    change χ (symbol _ _ 0 (c • (⟨1,a.unit_mem 0⟩ : weylPieces a 0))) = _
    rw [map_smul,symbol_one (weylPieces a) (weyl_mono a),map_smul,map_one,map_smul,a.symbol_one,Pi.smul_apply,Pi.one_apply]
  | succ n ih =>
    suffices ∃ h : u ∈ a.piece (n+1),
        χ (symbol (weylPieces a) (weyl_mono a) (n+1) ⟨u,h⟩) = a.symbol (n+1) u f from
      this.choose_spec
    apply a.step hu
    · intro v hv
      refine ⟨(weyl_mono a) (Nat.le_succ n) hv,?_⟩
      rw [(symbol_succ (weylPieces a) (weyl_mono a) n
        ⟨v,(weyl_mono a) (Nat.le_succ n) hv⟩).mpr hv,map_zero,a.zero_symbol hv,Pi.zero_apply]
    · intro y v hv
      rw [Nat.add_comm n]
      refine ⟨a.product (a.letter y) hv,?_⟩
      rw [← symbol_product (weylPieces a) (weyl_mono a) 1 n ⟨a.gen y,a.letter y⟩ ⟨v,hv⟩,map_mul,ih v hv,
        a.symbol_mul (a.letter y) hv,a.linear_symbol,Pi.mul_apply]
      exact congrArg (· * a.symbol n v f) (linear y)
    · rintro v w ⟨hv,ev⟩ ⟨hw,ew⟩
      refine ⟨Submodule.add_mem _ hv hw,?_⟩
      change χ (symbol _ _ (n+1)
        ((⟨v,hv⟩ : weylPieces a (n+1)) + ⟨w,hw⟩)) = _
      rw [map_add,map_add,ev,ew,map_add,Pi.add_apply]

theorem weyl_character [FiniteDimensional ℂ E] (hB : B.Nondegenerate) :
    ∃! f : E, (∀ y, χ (weylLinear a y) = B f y) ∧
      ∀ n u (hu : u ∈ a.piece n),
        χ (symbol (weylPieces a) (weyl_mono a) n ⟨u,hu⟩) = a.symbol n u f := by
  obtain ⟨f,hf⟩ := (B.toDual hB).surjective (χ.toLinearMap.comp (weylLinear a))
  have e : ∀ y, χ (weylLinear a y) = B f y := fun y ↦ (DFunLike.congr_fun hf y).symm
  refine ⟨f,⟨e,weyl_evaluation a χ f e⟩,fun g hg ↦ ?_⟩
  apply (B.toDual hB).injective
  exact LinearMap.ext fun y ↦ (hg.1 y).symm.trans (e y)

end BMSZ.AC.IdealTransfer
