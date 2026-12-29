import CombUnipotent.Annihilator.Comparison
import CombUnipotent.Annihilator.Tensor

/-! # Detecting a symbol on the filtered image of an algebra representation -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module BMSZ.Theory.MixedBound BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical

variable {R A : Type} [Ring R] [Algebra ℂ R] [Ring A] [Algebra ℂ A]

namespace Image
variable (B : Filtered R) (φ : R →ₐ[ℂ] A)

def left (a : Coordinate B.V) : Module.End ℂ A :=
  LinearMap.mulLeft ℂ (φ ((coordinates B).choose a).val)

theorem equiv (a : Coordinate B.V) (r : R) :
    φ.toLinearMap ((filtration B).act a r) = left B φ a (φ.toLinearMap r) := map_mul φ _ r

def levels : Layers B.V A := (filtration B).image φ.toLinearMap (left B φ) (equiv B φ)

def graded : (filtration B).Gr →ₗ[Poly B.V] (levels B φ).Gr :=
  ((filtration B).maps φ.toLinearMap (left B φ) (equiv B φ)).induced

theorem onto : Function.Surjective (graded B φ) :=
  (filtration B).onto_image φ.toLinearMap (left B φ) (equiv B φ)

theorem noetherian : IsNoetherian (Poly B.V) (levels B φ).Gr := by
  have := symbol_noetherian B
  exact isNoetherian_of_surjective _ (LinearMap.range_eq_top.mpr (onto B φ))

theorem covered (x : A) : (∃ n, x ∈ (levels B φ).space n) ↔ x ∈ φ.toLinearMap.range := by
  constructor
  · rintro ⟨n,r,_,hr⟩
    exact ⟨r,hr⟩
  · rintro ⟨r,rfl⟩
    obtain ⟨n,hn⟩ := exhaustive B r
    exact ⟨n+1,r,hn,rfl⟩

/-- The image filtration is strict by construction. Lift a lower
representative and subtract it to get a sequence in the actual kernel. -/
theorem graded_zero_iff (I : TwoSidedIdeal R) (ker : ∀ r, r ∈ I ↔ φ r = 0)
    (z : (filtration B).Gr) : graded B φ z = 0 ↔ z ∈ graded_ideal B I.asIdeal := by
  let q := (filtration B).maps φ.toLinearMap (left B φ) (equiv B φ)
  constructor
  · obtain ⟨w,rfl⟩ := (filtration B).lower.mkQ_surjective z
    intro h
    have hz : q.sections w ∈ (levels B φ).lower := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨u,hu,he⟩ := (filtration B).lift_lower φ.toLinearMap (left B φ) (equiv B φ) _ hz
    have hzero : (filtration B).lower.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hu
    refine ⟨w-u,?_,by rw [map_sub,hzero,sub_zero]⟩
    intro n
    apply (ker _).mpr
    change φ (w.val n - u.val n) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun t : (levels B φ).sections ↦ t.val n) he.symm
  · rintro ⟨w,hw,rfl⟩
    have hm : q.sections w = 0 := Subtype.ext (funext fun n ↦ (ker _).mp (hw n))
    change (levels B φ).lower.mkQ (q.sections w) = 0
    rw [hm]
    exact map_zero (levels B φ).lower.mkQ

/-- The identity symbol generates, so one relation kills the whole graded
image. This holds also when the image is zero. -/
theorem kills (I : TwoSidedIdeal R) (ker : ∀ r, r ∈ I ↔ φ r = 0)
    (p : Poly B.V) (hp : p • identity_symbol B ∈ graded_ideal B I.asIdeal)
    (z : (levels B φ).Gr) : p • z = 0 := by
  obtain ⟨w,rfl⟩ := onto B φ z
  have hw := generates_all B (Submodule.span (Poly B.V) {identity_symbol B})
    (Submodule.subset_span (Set.mem_singleton _)) w
  obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [← map_smul,smul_comm,map_smul,(graded_zero_iff B φ I ker _).mpr hp,smul_zero]

end Image
end BMSZ.Counting.Continuation.AV
