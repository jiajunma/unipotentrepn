import CombUnipotent.Analysis.IntegralCompactRanks
import CombUnipotent.Analysis.IntegralCycleSigns

/-! # Reduced sign readings on a list of actual orbit representatives -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

universe u
variable {G K V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart}
  {L M N : Type u}
  [AddCommGroup L] [Module (Poly V) L]
  [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {v : K → L →+ L} {w : K → M →+ M} {t : K → N →+ N}
  {u₀ : G → L →+ L} {u₁ : G → M →+ M} {u₂ : G → N →+ N}
  {ρ : K → G} {I : Ideal (Poly V)}
open BMSZ.Orbit.MYD _root_.ILS
variable {η : G →* ℂ} {O : OrbitRanks V xs}

def Placed (C : ClassicalSpace V) (O : OrbitRanks V xs) :=
  O.ideal = output C xs ∧ ∀ j ∈ O.points, O.matrix j ∈ C.p ∧
    ∃ E : ILS, Fits C (O.matrix j) E ∧ SYD.point E.unmark = j

structure Indexed (s : PolarOrbit.Cover G C) (O : OrbitRanks V xs) where
  ideal : O.ideal = output C xs
  slice : ∀ i : O.points, O.matrix i ∈ C.p
  base : O.points → ILS
  fits : ∀ i : O.points, Fits C (O.matrix i) (base i)
  signed : ∀ i : O.points, SYD.point (base i).unmark = i.val
  tests : ∀ i : O.points, RowTests s (O.matrix i)

def Placed.index (h : Placed C O) (s : PolarOrbit.Cover G C) : Indexed s O where
  ideal := h.1
  slice i := (h.2 i i.prop).1
  base i := (h.2 i i.prop).2.choose
  fits i := (h.2 i i.prop).2.choose_spec.1
  signed i := (h.2 i i.prop).2.choose_spec.2
  tests i := Classical.choice (row_tests s (h.2 i i.prop).1 (O.column i i.prop).nilpotent)

def Seq.scale {X Y Z : Type u} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    {a : K → X →+ X} {b : K → Y →+ Y} {c : K → Z →+ Z}
    (e : Seq (S := ℂ) a b c) (r : K → ℂ) :
    Seq (S := ℂ) (Characters.scale r a) (Characters.scale r b) (Characters.scale r c) :=
  ⟨e.j,e.q,e.inj,e.onto,e.exact,
    fun k x ↦ (map_smul e.j (r k) (a k x)).trans (congrArg (r k • ·) (e.left k x)),
    fun k y ↦ (map_smul e.q (r k) (b k y)).trans (congrArg (r k • ·) (e.right k y))⟩

namespace Indexed
variable [Module ℂ L] [IsScalarTower ℂ (Poly V) L]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  {d₀ : Compatible s u₀} {d : Compatible s u₁} {d₂ : Compatible s u₂}

variable (J : Indexed s O)

def term (η : G →* ℂ) (d : Compatible s u₁) (i : O.points) : MarkedCycle :=
  signs (J.tests i) (J.base i) (fun k ↦ action (J.tests i) η d k)

omit [FiniteDimensional ℂ V] in
theorem term_zero [Subsingleton M] (d : Compatible s u₁) (i : O.points) : J.term η d i = 0 :=
  (weight (J.tests i) η (J.base i)).zero (fun k ↦ d.fibre (fixes (J.tests i) k))

omit [FiniteDimensional ℂ V] in
theorem term_forget [Module.Finite (Poly V) M] (hη : Normal s η)
    (ha : d.Algebraic) (i : O.points) :
    forget (J.term η d i) = Finsupp.single i.val (finrank ℂ (Fibre M (O.matrix i)) : ℤ) := by
  have := finite_fibre M (O.matrix i)
  rw [term,signs_forget _ _ (system _ hη ha),J.signed]

theorem term_add [IsNoetherian (Poly V) M] (hη : Normal s η)
    (e : Seq (S := Poly V) u₀ u₁ u₂) (h₀ : d₀.Algebraic) (h : d.Algebraic)
    (h₂ : d₂.Algebraic) (hi : output C xs ≤ Module.annihilator (Poly V) M) (i : O.points) :
    J.term η d i = J.term η d₀ i + J.term η d₂ i := by
  have := Module.Finite.of_surjective e.q e.onto
  have := finite_fibre M (O.matrix i)
  let f := e.fibre d₀ d d₂ (J.slice i) (O.column i i.prop) hi (fixes (J.tests i))
  exact signs_add _ _ (f.scale (scalar (J.tests i) η))
    (system _ hη h₀) (system _ hη h) (system _ hη h₂)

end Indexed

end BMSZ.Analysis.SectionTen.Moment.Cycle
