import CombUnipotent.Analysis.QuaternionDoubledOscillator

/-! # Matching the thirty-two real phase weights, with multiplicity -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

open Weights
open QuaternionFrames (weights)
abbrev PlaneAxes := Axes 1 2 0

def singletonCoord (x : ℝ) : Coord 1 := fun _ ↦ x

/-- Relabel both spectra so the two blocks use the very same
one-dimensional spectrum on the symplectic side. -/
theorem plane_match (t : Coord 1) (r : ℝ) :
    ∃ e : PlaneAxes × PlaneAxes ≃ Fin 8 × Bool, ∀ i j,
      exp (Weights.axis (singletonCoord r) i) * exp (Weights.axis t j) =
        exp (pm |weights (t 0) r (e (i,j)).1| (e (i,j)).2) := by
  obtain ⟨a,b,⟨sa⟩,⟨sb⟩,⟨d⟩⟩ := QuaternionFrames.matching t (singletonCoord r)
  refine ⟨((Equiv.prodComm _ _).trans
    (Equiv.prodCongr sa.enum.symm sb.dual.enum.symm)).trans d.enum,fun i j ↦ ?_⟩
  have h := d.value (sa.enum.symm j,sb.dual.enum.symm i)
  simp only [sa.value,sb.dual.value,Equiv.apply_symm_apply] at h
  rw [mul_comm]
  exact h

def parts : Axes 2 2 0 ≃ Fin 2 × PlaneAxes where
  toFun x := Sum.elim (fun a ↦ (a.1,Sum.inl (0,a.2))) Fin.elim0 x
  invFun x := Sum.elim (fun a ↦ Sum.inl (x.1,a.2)) Fin.elim0 x.2
  left_inv x := by
    rcases x with ⟨i,j,b⟩|k
    · rfl
    · exact Fin.elim0 k
  right_inv x := by
    rcases x with ⟨i,⟨j,k,b⟩|u⟩
    · rw [Subsingleton.elim j 0]
      rfl
    · exact Fin.elim0 u

theorem parts_value (r : Coord 2) (i : Axes 2 2 0) :
    Weights.axis r i = Weights.axis (singletonCoord (r (parts i).1)) (parts i).2 := by
  rcases i with ⟨i,j,b⟩|k
  · rfl
  · exact Fin.elim0 k

def slot : Fin 2 × Fin 8 ≃ Fin 16 := finProdFinEquiv

theorem slot_weight (t : ℝ) (r : Coord 2) (i : Fin 2) (k : Fin 8) :
    pairWeight t r (slot (i,k)) = weights t (r i) k := by
  fin_cases i
  · change pairWeight t r (slot (0,k)) = weights t (r 0) k
    rw [show slot (0,k) = i₁ k by ext; simp [slot,i₁,finProdFinEquiv],weight₁]
  · change pairWeight t r (slot (1,k)) = weights t (r 1) k
    rw [show slot (1,k) = i₂ k by ext; simp [slot,i₂,finProdFinEquiv],weight₂]

theorem axis_match (r : Coord 2) (t : Coord 1) :
    ∃ e : Axes 2 2 0 × PlaneAxes ≃ Fin 16 × Bool, ∀ i j,
      exp (Weights.axis r i) * exp (Weights.axis t j) =
        exp (pm |pairWeight (t 0) r (e (i,j)).1| (e (i,j)).2) := by
  choose F hF using fun i ↦ plane_match t (r i)
  let p := (Equiv.prodCongr parts (Equiv.refl PlaneAxes)).trans (Equiv.prodAssoc _ _ _)
  let e := ((p.trans (Equiv.prodCongrRight F)).trans (Equiv.prodAssoc _ _ _).symm).trans
    (Equiv.prodCongr slot (Equiv.refl Bool))
  refine ⟨e,fun i j ↦ ?_⟩
  let a := F (parts i).1 ((parts i).2,j)
  change _ = exp (pm |pairWeight (t 0) r (slot ((parts i).1,a.1))| a.2)
  rw [slot_weight,parts_value]
  exact hF (parts i).1 _ _

theorem matching (r : Coord 2) (t : Coord 1) :
    ∃ (a : Coord 8) (b : Coord 4), Nonempty (Spectrum 2 0 r a) ∧
      Nonempty (Spectrum 2 0 t b) ∧
      Nonempty (Weights.Symplectic a (fun j ↦ (b j)⁻¹) (fun i ↦ |pairWeight (t 0) r i|)) := by
  obtain ⟨e,he⟩ := axis_match r t
  let f : Fin 8 ≃ Axes 2 2 0 := (Fintype.equivFinOfCardEq (axes_card 2 2 0)).symm
  let g : Fin 4 ≃ PlaneAxes := (Fintype.equivFinOfCardEq (axes_card 1 2 0)).symm
  let a i := exp (Weights.axis r (f i))
  let b j := exp (Weights.axis t (g j))
  let sb : Spectrum 2 0 t b := ⟨g,fun _ ↦ rfl⟩
  refine ⟨a,b,⟨f,fun _ ↦ rfl⟩,⟨sb⟩,⟨⟨fun _ ↦ abs_nonneg _,
    (Equiv.prodCongr f sb.dual.enum).trans e,?_⟩⟩⟩
  intro x
  rw [sb.dual.value]
  exact he _ _


end BMSZ.Analysis.Principal.Model.Doubled
