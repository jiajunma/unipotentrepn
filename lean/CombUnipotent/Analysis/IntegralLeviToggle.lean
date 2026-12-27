import CombUnipotent.Analysis.IntegralLeviSigns

/-! # Flipping any finite set of probe signs preserves admissibility -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical
universe u
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {η : G →* ℂ} {E F : ILS} {b : Kind} {χ : G → ℂ}
  {A B : isotropy C x →* ℂ} {g : V ≃ₗ[ℂ] V}


open Graded.Levi
namespace Datum

omit [FiniteDimensional ℂ V] in
theorem flip (e : Datum s x) (hA : AlgebraicOn A) (hs : ∀ g, A g ^ 2 = 1) :
    ∃ f : Datum s x, ∀ i, ∀ h : Central C x (s.rep i),
      f.action i = e.action i * A ⟨s.rep i,s.compact i,h⟩ := by
  have hp : AlgebraicOn (e.twist * A) := by
    obtain ⟨P,hP⟩ := e.polynomial
    obtain ⟨Q,hQ⟩ := hA
    exact ⟨P*Q,fun g ↦ by rw [MonoidHom.mul_apply,hP,hQ,map_mul]⟩
  have he (i) (h : Central C x (s.rep i)) : unvacuum s x (e.twist*A) i =
      e.action i * A ⟨s.rep i,s.compact i,h⟩ := by
    unfold action unvacuum
    rw [dite_eq_left h,dite_eq_left h,MonoidHom.mul_apply,div_mul_eq_mul_div]
  have ht : SquareCondition s x (unvacuum s x (e.twist*A)) := by
    intro p h k hk
    have hz (z) : unvacuum s x (e.twist*A) (k z) ^ 2 = e.action (k z) ^ 2 := by
      rw [he _ (hk.central z),mul_pow,hs,mul_one]
    simp_rw [hz]
    exact e.square p h k hk
  exact ⟨⟨_,hp,ht⟩,he⟩

variable (T : RowTests s x)

theorem toggle (hr : Realizes C b) (hx : x ∈ C.p) (hn : IsNilpotent x)
    (e : Datum s x) (I : Finset T.rows) :
    ∃ f : Datum s x, ∀ i, f.action (T.lift i) = e.action (T.lift i) *
      (if i ∈ I then -1 else 1) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨e,by simp⟩
  | insert j I hj ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨A,hA,hs,ha⟩ := active_sign hr hx hn j.val ((T.active _).mp j.prop)
    obtain ⟨d,hd⟩ := f.flip hA hs
    refine ⟨d,fun i ↦ ?_⟩
    rw [hd _ (T.probe i).toCentral,hf,ha]
    change _ * row C x (s.rep (T.lift i)) _ _ = _
    rw [(T.probe i).test]
    by_cases h : i = j
    · subst i
      simp [hj]
    have he : ¬(j.val.1 = i.val.1 ∧ j.val.2 = i.val.2) :=
      fun hh ↦ h (Subtype.ext (Prod.ext hh.1 hh.2)).symm
    simp [h,he]

end Datum

end BMSZ.Analysis.SectionTen.Moment.Cycle
