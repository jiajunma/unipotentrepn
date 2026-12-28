import CombUnipotent.Theory.WavefrontGermError

/-! # All powers of the contraction parameter dominate the error uniformly -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

variable {p : CharacterSpace.Parabolic L G} {A : Tests C p.source} {B : Tests C p.target}
    {hp : Isotropic C P} {ν : Measure (Vertical C P)} {b : ℕ}
variable (W : Coordinates hp ν p A B) (H : Haar ν b)
    {φ ψ : SchwartzMap (Chart V) ℂ}

include H W in
theorem Coordinates.uniform (e : Related hp ν φ ψ) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Function.support (difference p A B b φ ψ t).val ⊆ Function.support W.J ∧
      ∀ l, ‖(difference p A B b φ ψ t).val l‖ ≤ K * t ^ m := by
  obtain ⟨D,hD,h⟩ := W.separation
  obtain ⟨E,hE,hj⟩ := W.bounded
  obtain ⟨F,hF,hf⟩ := tail H φ m hD
  refine ⟨E*F,mul_nonneg hE hF,?_⟩
  intro t ht ht'
  constructor
  · intro l hl he
    apply hl
    rw [W.difference_eq H e ht ht' l,he,zero_mul]
  intro l
  rw [W.difference_eq H e ht ht' l]
  by_cases he : W.J l = 0
  · rw [he,zero_mul,norm_zero]; positivity
  rw [norm_mul,mul_assoc]
  apply mul_le_mul (hj l) _ (norm_nonneg _) hE
  exact hf _ ht ht' (A.log l) (fun v ↦ W.c (act (A.log l) v) - W.d l)
    (fun v ↦ (norm_sub_le _ _).trans ((add_le_add (W.left _) (W.right _)).trans
      (by norm_num))) (h _ he)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
