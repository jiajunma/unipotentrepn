import CombUnipotent.Analysis.IntegralLeviSquare

/-! # Admissible equivariant lines at the matrix stabilizer -/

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


def unvacuum (s : PolarOrbit.Cover G C) (x : Module.End ℂ V) (A : isotropy C x →* ℂ)
    (i : G) : ℂ := if h : Central C x (s.rep i) then
    A ⟨s.rep i,s.compact i,h⟩ / s.vacuum i else 0

omit [FiniteDimensional ℂ V] in
theorem unvacuum_at (A : isotropy C x →* ℂ) {i : G} (h : Central C x (s.rep i)) :
    s.vacuum i * unvacuum s x A i = A ⟨s.rep i,s.compact i,h⟩ := by
  rw [unvacuum,dite_eq_left h,mul_div_cancel₀ _ (char_nonzero _ _)]

/-- A line is stored by its algebraic vacuum twist on the matrix stabilizer.
Untwisting recovers its action on the cover. -/
@[ext] structure Datum (s : PolarOrbit.Cover G C) (x : Module.End ℂ V) where
  twist : isotropy C x →* ℂ
  polynomial : Levi.AlgebraicOn twist
  square : SquareCondition s x (unvacuum s x twist)

namespace Datum

variable (e : Datum s x)

abbrev action := unvacuum s x e.twist

omit [FiniteDimensional ℂ V] in
theorem action_one : e.action 1 = 1 := by
  have h : Central C x (s.rep 1) := by rw [map_one];exact ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩
  have h₀ : (⟨s.rep 1,s.compact 1,h⟩ : isotropy C x) = 1 := Subtype.ext (map_one _)
  rw [action,unvacuum,dite_eq_left h,h₀,map_one,map_one,div_one]

omit [FiniteDimensional ℂ V] in
theorem action_mul {i j : G} (hi : Central C x (s.rep i)) (hj : Central C x (s.rep j)) :
    e.action (i*j) = e.action i * e.action j := by
  let a : isotropy C x := ⟨s.rep i,s.compact i,hi⟩
  let b : isotropy C x := ⟨s.rep j,s.compact j,hj⟩
  have h : Central C x (s.rep (i*j)) := by rw [map_mul];exact (a*b).prop.2
  have hu : (⟨s.rep (i*j),s.compact _,h⟩ : isotropy C x) = a*b := Subtype.ext (map_mul _ _ _)
  unfold action unvacuum
  rw [dite_eq_left h,
    dite_eq_left hi,dite_eq_left hj,hu,map_mul,map_mul,div_mul_div_comm]

theorem read (hr : Realizes C b) (hx : x ∈ C.p) (hn : IsNilpotent x) (hc : Correction s η) :
    ∃ E : ILS, Nonempty (Reading s x E η e.action) ∧ Fits C x E ∧ MYD.Typed b E := by
  obtain ⟨m,hm⟩ := hc
  obtain ⟨l,p,q,h₀,h₁,h₂⟩ := Graded.powers hr hx hn e.polynomial m
  let R : ScalarRows s x η e.action :=
    ⟨l,p,q,h₀,h₁,fun i hi ↦ by
      apply mul_left_cancel₀ (char_nonzero s.vacuum i)
      rw [action,unvacuum_at _ hi,h₂,← mul_assoc,hm]⟩
  obtain ⟨T⟩ := row_tests s hx hn
  have he := read_matrix C R.nil
  exact ⟨_,⟨R.reading T he⟩,diagram_fits T he _,diagram_typed T hr hx he _⟩

omit [FiniteDimensional ℂ V] in
theorem of_line {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] {u : G → M →+ M} {d : Polarized.Compatible s u}
    (ha : d.Algebraic) (L : Line d x χ) (h : FibreAdmissible d x) :
    ∃ e : Datum s x, ∀ i, Central C x (s.rep i) → e.action i = χ i := by
  obtain ⟨A,hA,hf⟩ := matrix_character L ha
  have he (i) (hi : Central C x (s.rep i)) : unvacuum s x A i = χ i := by
    apply mul_left_cancel₀ (char_nonzero s.vacuum i)
    rw [unvacuum_at _ hi,hf i hi]
  have hd : SquareCondition s x (unvacuum s x A) := by
    intro p hp k hk
    have h' := (fibre_iff L).mp h p hp k hk
    simpa only [fun z ↦ he (k z) (hk.central z)] using h'
  exact ⟨⟨A,hA,hd⟩,he⟩

end Datum

end BMSZ.Analysis.SectionTen.Moment.Cycle
