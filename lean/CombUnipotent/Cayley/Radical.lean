import CombUnipotent.Cayley.Reductive
import CombUnipotent.Cayley.Splitting

/-! # The largest normal unipotent subgroup of the graded nilpotent stabilizer -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable {X A B : Module.End ℂ V}

theorem commute_power (h : delta X X B = 0) (k : ℕ) : delta X X (B^k) = 0 := by
  induction k with
  | zero => rw [pow_zero,delta_one]
  | succ k ih => rw [pow_succ,delta_comp X X,ih,h,mul_zero,zero_mul,add_zero]

theorem power_difference (ha : delta X X A = 0) (hb : delta X X B = 0)
    (h : A - B ∈ range (delta X X)) (k : ℕ) : A^k - B^k ∈ range (delta X X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := (range (delta X X)).add_mem
      (compose_left ha ih) (compose_right h (commute_power hb k))
    rwa [mul_sub,sub_mul,sub_add_sub_cancel,← pow_succ',← pow_succ'] at he

theorem matches_power (b : group t) (k : ℕ) :
    Normal.Matches t t ((b.val.toLinearMap - 1)^k) := by
  intro a
  apply delta_zero.mp
  apply commute_power
  rw [map_sub,delta_one,sub_zero]
  exact delta_zero.mpr ((member b).2 a)

variable [FiniteDimensional ℂ V]

theorem preserves_unipotent {a : Central t} (ha : IsNilpotent (a.val.toLinearMap - 1)) :
    IsNilpotent ((projection t a).val.toLinearMap - 1) := by
  obtain ⟨k,hk⟩ := ha
  let b := projection t a
  have hd : delta t.X t.X b.val.toLinearMap = 0 := delta_central (sectionMap _ b)
  have hz : Normal.Matches t t 0 := fun _ _ ↦ by simp
  refine ⟨k,(Normal.rotated_iff.mp (matches_power b k)).unique (Normal.rotated_iff.mp hz) ?_⟩
  rw [show t.rotated.E = t.X from t.map_X,sub_zero]
  have hh := power_difference (X := t.X) (A := b.val.toLinearMap - 1)
    (B := a.val.toLinearMap - 1) (by rw [map_sub,hd,delta_one,sub_zero])
    (by rw [map_sub,delta_central,delta_one,sub_zero]) (by
      rw [sub_sub_sub_cancel_right,← neg_sub]
      exact (range _).neg_mem (projects a)) k
  rwa [hk,sub_zero] at hh

theorem maximal {U : Subgroup (Central t)} [hn : U.Normal] (hu : AllUnipotent U) :
    U ≤ kernel t := by
  have hp : Function.Surjective (projection t) := fun b ↦ ⟨_,retract b⟩
  have := hn.map _ hp
  have ht : AllUnipotent (U.map (projection t)) := by
    rintro _ ⟨a,ha,rfl⟩
    exact preserves_unipotent (hu a ha)
  rw [kernel,← MonoidHom.comap_bot,← Subgroup.map_le_iff_le_comap,reductive ht]

theorem radical (t : Normal C) :
    IsGreatest {U : Subgroup (Central t) | U.Normal ∧ AllUnipotent U} (kernel t) :=
  ⟨⟨inferInstance,fun _ h ↦ unipotent h⟩,fun U h ↦ by
    have : U.Normal := h.1
    exact maximal h.2⟩

end Levi

end BMSZ.Cayley
