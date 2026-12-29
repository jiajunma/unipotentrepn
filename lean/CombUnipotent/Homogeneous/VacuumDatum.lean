import CombUnipotent.Homogeneous.RatioCharacter

/-! # Transport of an admissible line without changing its covered action -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
  {O : OrbitRanks V xs} {b : Analysis.Kind} {η : G →* ℂ}
  {t : Cover G C} {x : Module.End ℂ V}
  [FiniteDimensional ℂ V]
  (h : s.rep = t.rep) (a : Correction s η) (d : Correction t η)

open Stabilizer Graded.Levi Orbit.MYD _root_.ILS

include h

omit [FiniteDimensional ℂ V] in
theorem vacuum_square_change {χ : G → ℂ} (hχ : SquareCondition s x χ) :
    SquareCondition t x χ := by
  intro p hp k hk
  apply hχ p hp k
  exact ⟨hk.origin,fun z ↦ by rw [h];exact hk.central z,fun v u ↦ by rw [h]; exact hk.velocity v u⟩

include a d in
theorem change_datum_exists (e : Cycle.Datum s x) :
    ∃ f : Cycle.Datum t x, f.action = e.action := by
  obtain ⟨A,hA,ha⟩ := ratio_character h a d x
  have hp : AlgebraicOn (A * e.twist) := by
    obtain ⟨P,hP⟩ := hA
    obtain ⟨Q,hQ⟩ := e.polynomial
    exact ⟨P*Q,fun g ↦ by rw [MonoidHom.mul_apply,hP,hQ,map_mul]⟩
  have he : unvacuum t x (A * e.twist) = e.action := by
    funext i
    by_cases hi : Central C x (s.rep i)
    · have hi' : Central C x (t.rep i) := h ▸ hi
      have ht : (⟨t.rep i,t.compact i,hi'⟩ : isotropy C x) =
          ⟨s.rep i,s.compact i,hi⟩ := Subtype.ext (DFunLike.congr_fun h.symm i)
      apply mul_left_cancel₀ (char_nonzero t.vacuum i)
      rw [unvacuum_at _ hi',ht,MonoidHom.mul_apply,← ha i hi,mul_assoc,Cycle.Datum.action,
        unvacuum_at _ hi]
    have hi' : ¬ Central C x (t.rep i) := h ▸ hi
    rw [Cycle.Datum.action,unvacuum,dite_eq_right hi',unvacuum,dite_eq_right hi]
  have hsq : SquareCondition t x (unvacuum t x (A * e.twist)) := by
    rw [he]
    exact vacuum_square_change h e.square
  exact ⟨⟨_,hp,hsq⟩,he⟩

def changeDatum (e : Cycle.Datum s x) : Cycle.Datum t x :=
  (change_datum_exists h a d e).choose

theorem changeDatum_action (e : Cycle.Datum s x) : (changeDatum h a d e).action = e.action :=
  (change_datum_exists h a d e).choose_spec

end BMSZ.Homogeneous
