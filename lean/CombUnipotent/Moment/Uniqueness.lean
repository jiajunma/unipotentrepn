import CombUnipotent.Moment.Matching

/-! # Injectivity of the signed diagram invariant on the complex symmetric orbits -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Signed
open ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

variable {T U : Module.End ℂ V} {E F : SYD} [FiniteDimensional ℂ V]

theorem ratio_commutes (ht : T ∈ C.g) (hu : U ∈ C.g) (f : V ≃ₗ[ℂ] V)
    (hf : ∀ x, U (f x) = f (T x)) (x : V) :
    T ((Space.graded C).ratio (Space.graded C) f x) =
      (Space.graded C).ratio (Space.graded C) f (T x) := by
  let A := Space.graded C
  have hs (y z) : A.B (T y) z = -A.B y (T z) := eq_neg_of_add_eq_zero_left (ht y z)
  have hk (y z) : A.B (U y) z = -A.B y (U z) := eq_neg_of_add_eq_zero_left (hu y z)
  apply sub_eq_zero.mp
  apply A.nd.1
  intro y
  change A.B (T (A.ratio A f x) - A.ratio A f (T x)) y = 0
  rw [LinearMap.BilinForm.sub_left,hs,Space.ratio_apply,Space.ratio_apply,
    ← hf,← hf,hk,sub_self]

theorem conjugate (ht : T ∈ C.p) (hu : U ∈ C.p)
    (hp : ∀ n, pair C T n = pair C U n) (nt : IsNilpotent T) (nu : IsNilpotent U) :
    U ∈ Mode.graded.orbit C T := by
  obtain ⟨f,hf,hs⟩ := graded_match C ht hu hp nt nu
  let A := Space.graded C
  obtain ⟨g,hg,hkeep⟩ := A.adjust_all A f hs
  have hi := hkeep T U hf (ratio_commutes C ht.1 hu.1 f hf)
  refine ⟨g,(Space.graded_iff C g).mp hg,LinearMap.ext fun x ↦ ?_⟩
  rw [LinearEquiv.conj_apply_apply,← hi,g.apply_symm_apply]

theorem orbit_iff (ht : T ∈ C.p) (hu : U ∈ C.p) (r : Reads C T E) (s : Reads C U F) :
    U ∈ Mode.graded.orbit C T ↔ ∀ n, E.value n = F.value n := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (r.conj ht ha).unique s
  · intro h
    apply conjugate C ht hu _ r.nilpotent s.nilpotent
    intro i
    rw [r.rows,s.rows,h]

theorem orbit_eq (ht : T ∈ C.p) (r : Reads C T E) :
    Mode.graded.orbit C T = {U | U ∈ C.p ∧ Reads C U E} := by
  ext U
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨C.conj_mem_p ha ht,r.conj ht ha⟩
  · rintro ⟨hu,s⟩
    exact (orbit_iff C ht hu r s).mpr fun _ ↦ rfl

end Signed

end BMSZ.Moment
