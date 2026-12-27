import CombUnipotent.Cayley.LiftCharacters

/-! # Equation (9.16) for the actual double cover, with genuineness of the original fibre -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable [FiniteDimensional ℂ V]
variable {s : Analysis.Kind}
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis.SectionTen.Moment.Cycle BMSZ.Orbit.MYD
variable {G : Type*} [Group G] {p : PolarOrbit.Cover G C}
  {E : ILS} {η : G →* ℂ} {χ : G → ℂ}
namespace Lift
variable {a b : V ≃ₗ[ℂ] V} {i j : G}

open PolarOrbit.Graded
variable (m : ℤ)

omit [FiniteDimensional ℂ V] in
theorem central_one (C : ClassicalSpace V) (x : Module.End ℂ V) :
    PolarOrbit.Central C x 1 := ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩

theorem action_above_one {x : Module.End ℂ V} (hc : Correction p η) (e : Datum p x)
    (h : p.rep i = 1) : e.action i = η i := by
  have ha : PolarOrbit.Central C x (p.rep i) := by rw [h];exact central_one C x
  have hb : PolarOrbit.Central C x (p.rep 1) := by rw [map_one];exact central_one C x
  have k := matrix_independent hc e i 1 ha hb (h.trans (map_one _).symm)
  rw [e.action_one,map_one,div_one,div_eq_iff (char_nonzero _ _),one_mul] at k
  exact k

theorem sign_on_fibre {x : Module.End ℂ V} (e : Datum (double C m) x) :
    e.action (deck C) = -1 :=
  (action_above_one (double_correction C m) e (i := deck C) rfl).trans (genuine C).2

theorem on_radical (hc : Correction p η) (H : Standard p η) (e : Datum p t.X)
    (u : radical H t) : e.action u.val.val = 1 := by
  have h := descended_action hc e u.val
  obtain ⟨hk,hη⟩ := (mem_radical H _).mp u.prop
  rw [hη,div_one,MonoidHom.mem_ker.mp hk,map_one,map_one,map_one] at h
  exact h

variable (hr : Realizes C s)

theorem linear_markings (hn : Nonempty (Datum (linear C m) t.X)) :
    Set.BijOn (Datum.label hr t.minus t.nilpotent (linear_correction C m))
      Set.univ (markings t hr.row) :=
  equation_9_16 hr (linear_correction C m) hn

theorem double_markings (hn : Nonempty (Datum (double C m) t.X)) :
    Set.BijOn (Datum.label hr t.minus t.nilpotent (double_correction C m))
      Set.univ (markings t hr.row) :=
  equation_9_16 hr (double_correction C m) hn

end Lift

end Levi

end BMSZ.Cayley
