import CombUnipotent.Theory.MixedBoundFilteredLayers

/-! # The principal symbol of one generates the graded module -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R]
variable (B : Filtered R)


def identity_term : (filtration B).space 1 :=
  ⟨1,by
    change (1:R) ∈ B.V ^ 0
    rw [pow_zero]
    exact Submodule.mem_one.mpr ⟨1,map_one _⟩⟩

def identity_symbol : (filtration B).Gr :=
  (filtration B).term 1 (identity_term B)

variable (U : Submodule (Poly B.V) (filtration B).Gr)
  (hu : identity_symbol B ∈ U)

include hu in
theorem generates_term (n : ℕ) (r : R) (hr : r ∈ B.V ^ n) :
    (filtration B).term (n+1) ⟨r,hr⟩ ∈ U := by
  induction n generalizing r with
  | zero =>
    obtain ⟨c,hc⟩ := Submodule.mem_one.mp ((pow_zero B.V) ▸ hr)
    subst r
    have h : (⟨algebraMap ℂ R c,hr⟩ : (filtration B).space 1) =
        c • (identity_term B) := by
      apply Subtype.ext
      exact (Algebra.smul_def c (1:R)).trans (mul_one _) |>.symm
    rw [h,map_smul]
    exact (U.restrictScalars ℂ).smul_mem c hu
  | succ n ih =>
    suffices ∀ x ∈ B.V * B.V ^ n, ∃ hx : x ∈ B.V ^ (n+1),
        (filtration B).term (n+1+1) ⟨x,hx⟩ ∈ U by
      exact (this r (by rw [← pow_succ']; exact hr)).choose_spec
    intro x hx
    refine Submodule.mul_induction_on (C := fun x ↦ ∃ hx : x ∈ B.V ^ (n+1),
      (filtration B).term (n+1+1) ⟨x,hx⟩ ∈ U) hx ?_ ?_
    · intro y hy z hz
      obtain ⟨a,ha⟩ := occurs B y hy
      have he : y*z ∈ B.V ^ (n+1) := by rw [pow_succ']; exact Submodule.mul_mem_mul hy hz
      refine ⟨he,?_⟩
      have h := (filtration B).term_act (n+1) ⟨z,hz⟩ a
      have ht : (⟨y*z,he⟩ : (filtration B).space (n+1+1)) =
          ⟨(filtration B).act a z,(filtration B).step a (n+1) z hz⟩ := by
        apply Subtype.ext
        exact congrArg (fun f : End ℂ R ↦ f z) ha.symm
      rw [ht,h]
      exact U.smul_mem _ (ih z hz)
    · intro y z hy hz
      obtain ⟨hy,hy'⟩ := hy
      obtain ⟨hz,hz'⟩ := hz
      refine ⟨(B.V ^ (n+1)).add_mem hy hz,?_⟩
      change (filtration B).term (n+1+1) (⟨y,hy⟩ + ⟨z,hz⟩) ∈ U
      rw [map_add]
      exact U.add_mem hy' hz'


include hu in
theorem generates_all (z : (filtration B).Gr) : z ∈ U := by
  obtain ⟨v,rfl⟩ := (filtration B).lower.mkQ_surjective z
  obtain ⟨N,hN⟩ := v.prop.2
  rw [(filtration B).expand v N hN]
  apply U.sum_mem
  rintro (_|n) _
  · have he : (⟨v.val 0,v.prop.1 0⟩ : (filtration B).space 0) = 0 :=
      Subtype.ext ((filtration B).degree_zero v)
    rw [he,map_zero]
    exact U.zero_mem
  exact generates_term B U hu n _ (v.prop.1 (n+1))

end BMSZ.Theory.MixedBound
