import CombUnipotent.Theory.MixedBoundNormalLetters

/-! # The degree of a lift of each homogeneous class -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) {r : ℕ}
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds.Weak
variable (b : Basis (Fin r) ℂ (Module.End ℂ B.V))


def represented (n : ℕ) (z : GradedQuotient B I) : Prop :=
  ∃ p : MvPolynomial (Fin r) ℂ, p.totalDegree ≤ n ∧ z = on_coordinates B I b.coord p

theorem represented_add {n : ℕ} {y z : GradedQuotient B I}
    (hy : represented B I b n y) (hz : represented B I b n z) :
    represented B I b n (y+z) := by
  obtain ⟨p,hp,rfl⟩ := hy
  obtain ⟨q,hq,rfl⟩ := hz
  exact ⟨p+q,(totalDegree_add p q).trans (max_le hp hq),(map_add _ _ _).symm⟩

theorem word_lift (n : ℕ) (x : R) (hx : x ∈ B.V ^ n) :
    represented B I b n (principal B I n ⟨x,hx⟩) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨c,hc⟩ := Submodule.mem_one.mp ((pow_zero B.V) ▸ hx)
    subst x
    have h : (⟨algebraMap ℂ R c,hx⟩ : (B.V ^ 0 : Submodule ℂ R)) =
        c • (⟨1,(identity_term B).prop⟩ : (B.V ^ 0 : Submodule ℂ R)) := by
      apply Subtype.ext
      exact (Algebra.smul_def c (1:R)).trans (mul_one _) |>.symm
    rw [h]
    exact ⟨C c,(totalDegree_C c).le,constant_symbol B I b c⟩
  | succ n ih =>
    suffices ∀ y ∈ B.V * B.V ^ n, ∃ hy : y ∈ B.V ^ (n+1),
        represented B I b (n+1) (principal B I (n+1) ⟨y,hy⟩) by
      exact (this x (by rw [← pow_succ']; exact hx)).choose_spec
    intro y hy
    refine Submodule.mul_induction_on (C := fun y ↦ ∃ hy : y ∈ B.V ^ (n+1),
      represented B I b (n+1) (principal B I (n+1) ⟨y,hy⟩)) hy ?_ ?_
    · intro y hy z hz
      obtain ⟨a,ha⟩ := occurs B y hy
      have he : y*z ∈ B.V ^ (n+1) := by rw [pow_succ']; exact Submodule.mul_mem_mul hy hz
      refine ⟨he,?_⟩
      have ht : (⟨y*z,he⟩ : (B.V ^ (n+1) : Submodule ℂ R)) =
          ⟨(filtration B).act a z,(filtration B).step a (n+1) z hz⟩ := by
        apply Subtype.ext
        exact congrArg (fun f : End ℂ R ↦ f z) ha.symm
      obtain ⟨p,hp,hp'⟩ := ih z hz
      obtain ⟨q,hq,heq⟩ := replace_product B I b a p
      rw [ht,product_symbol B I a n z hz,hp']
      exact ⟨q,hq.trans (Nat.add_le_add_right hp _),heq⟩
    · intro y z hy hz
      obtain ⟨hy,hy'⟩ := hy
      obtain ⟨hz,hz'⟩ := hz
      refine ⟨(B.V ^ (n+1)).add_mem hy hz,?_⟩
      change represented B I b (n+1) (principal B I (n+1) (⟨y,hy⟩ + ⟨z,hz⟩))
      rw [map_add]
      exact represented_add B I b hy' hz'

end BMSZ.Theory.MixedBound
