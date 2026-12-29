import CombUnipotent.Analytic.FamilyModel

/-! # Conjugacy, brackets and the center in product coordinates -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_unit_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} :
    Function.Bijective (fun u : (FamilyAlgebra n)ˣ => fun i => familyUnitAt n i u) := by
  refine ⟨?_, ?_⟩
  · intro u v h
    apply Units.ext
    funext i
    exact congrArg Units.val (congrFun h i)
  · intro v
    refine ⟨familyUnits n v, ?_⟩
    funext i
    exact Units.ext rfl

theorem family_conjugation_at {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (u :
    (FamilyAlgebra n)ˣ) (x : FamilyAlgebra n) (i : ι) :
    (unitData (FamilyAlgebra n)).adj u x i = (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)).adj
      (familyUnitAt n i u) (x i) := by
  rfl

theorem family_conjugators {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (x y :
    FamilyAlgebra n) :
    {u : (FamilyAlgebra n)ˣ | (unitData (FamilyAlgebra n)).adj u x = y} = {u | ∀ i, (unitData
      (Matrix (Fin (n i)) (Fin (n i)) ℂ)).adj (familyUnitAt n i u) (x i) = y i} := by
  refine Set.ext fun u => ?_
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    exact funext h

theorem family_orbit_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x y : FamilyAlgebra
    n} :
    y ∈ adjointOrbit (unitData (FamilyAlgebra n)) x ↔ ∀ i, y i ∈ adjointOrbit (unitData (Matrix
      (Fin (n i)) (Fin (n i)) ℂ)) (x i) := by
  classical
  constructor
  · rintro ⟨u, hu⟩ i
    exact ⟨familyUnitAt n i u, congrFun hu i⟩
  · intro h
    have h' : ∀ i, ∃ u : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ,
        (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)).adj u (x i) = y i := h
    choose u hu using h'
    exact ⟨familyUnits n u, funext fun i => hu i⟩

theorem family_fix_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x y : FamilyAlgebra n}
    :
    y ∈ lieFix x ↔ ∀ i, y i ∈ lieFix (x i) := by
  change ⁅x, y⁆ = 0 ↔ ∀ i, ⁅x i, y i⁆ = 0
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

theorem family_bracket_equations {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} (t : ∀ i, Triple (h i) (e i) (f i)) :
    ⁅e,f⁆ = h ∧ ⁅h,e⁆ = (2 : ℕ) • e ∧ ⁅h,f⁆ = -((2 : ℕ) • f) := by
  have H : ∀ i, ⁅e i, f i⁆ = h i ∧ ⁅h i, e i⁆ = (2 : ℕ) • e i ∧
      ⁅h i, f i⁆ = -((2 : ℕ) • f i) := by
    intro i
    rcases t i with ht | ⟨hh, he, hf⟩
    · exact ⟨ht.lie_e_f, ht.lie_h_e_nsmul, ht.lie_h_f_nsmul⟩
    · simp [hh, he, hf]
  refine ⟨?_, ?_, ?_⟩
  · funext i
    exact (H i).1
  · funext i
    exact (H i).2.1
  · funext i
    exact (H i).2.2

theorem family_triple_at {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} (t : Triple h e f) (i : ι) :
    Triple (h i) (e i) (f i) := by
  exact map_triple (familyLieAt n i) t

end BMSZ.Counting.Analytic
