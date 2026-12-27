import CombUnipotent.Analysis.VacuumCartan

/-!
# Opposite-weight matching for the two rank-one axes

For any multiplicity, construct the parameters of the Schrödinger dilation
directly from both real coordinates. We work with all signs of the coordinates.
-/

noncomputable section
namespace BMSZ.Analysis.Vacuum
open Weights RankOne Real

variable {c : ℕ}

abbrev Lines (c : ℕ) := Fin c × Fin c × Bool

private def strip (c : ℕ) : Axes 1 c 0 ≃ Fin c × Bool where
  toFun v := Sum.elim Prod.snd Fin.elim0 v
  invFun v := .inl (0,v)
  left_inv v := by
    rcases v with ⟨i,j,b⟩|k
    · rw [Subsingleton.elim i 0]; rfl
    · exact Fin.elim0 k
  right_inv _ := rfl

private theorem strip_axis (t : Coord 1) (i : Axes 1 c 0) :
    axis t i = pm (t 0) (strip c i).2 := by
  rcases i with ⟨i,j,b⟩|k
  · rw [Subsingleton.elim i 0]; rfl
  · exact Fin.elim0 k

private def signed (x y : ℝ) (i : Lines c) := x + pm y i.2.2

/-- Choose one of the two opposite tensor lines. The last Boolean
records whether the chosen line carries the positive parameter. -/
private def matchLines (c : ℕ) (x y : ℝ) :
    (Fin c × Bool) × (Fin c × Bool) ≃ Lines c × Bool where
  toFun v :=
    let i := (v.1.1, v.2.1, if v.1.2 then v.2.2 else !v.2.2)
    (i, if 0 ≤ signed x y i then v.1.2 else !v.1.2)
  invFun v :=
    let s := if 0 ≤ signed x y v.1 then v.2 else !v.2
    ((v.1.1, s), (v.1.2.1, if s then v.1.2.2 else !v.1.2.2))
  left_inv v := by
    rcases v with ⟨⟨i,_|_⟩,j,_|_⟩ <;> simp
  right_inv v := by
    rcases v with ⟨⟨i,j,_|_⟩,_|_⟩ <;> simp

private theorem match_value (x y : ℝ) (v : (Fin c × Bool) × (Fin c × Bool)) :
    pm x v.1.2 + pm y v.2.2 =
      pm |signed x y (matchLines c x y v).1| (matchLines c x y v).2 := by
  rcases v with ⟨⟨i,_|_⟩,j,_|_⟩ <;>
    simp [pm, signed, matchLines] <;> split_ifs with h <;>
    rw [abs_eq_max_neg] <;> (first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]) <;> ring

private def number (c : ℕ) : Lines c ≃ Fin (2*c*c) :=
  Fintype.equivFinOfCardEq (by simp [Lines]; ring)

def dilation (c : ℕ) (t r : Coord 1) : Coord (2*c*c) :=
  fun i ↦ |signed (t 0) (r 0) ((number c).symm i)|

theorem matching (c : ℕ) (t r : Coord 1) :
    ∃ (a b : Fin (2*c*1 + 0) → ℝ), Nonempty (Spectrum c 0 t a) ∧
      Nonempty (Spectrum c 0 r b) ∧
      Nonempty (Symplectic a (fun i ↦ (b i)⁻¹) (dilation c t r)) := by
  let e := (Fintype.equivFinOfCardEq (axes_card 1 c 0)).symm
  let a i := exp (axis t (e i))
  let b i := exp (axis r (e i))
  let s : Spectrum c 0 t a := ⟨e, fun _ ↦ rfl⟩
  let s' : Spectrum c 0 r b := ⟨e, fun _ ↦ rfl⟩
  let σ := s.enum.trans (strip c)
  let τ := s'.dual.enum.trans (strip c)
  let d := ((Equiv.prodCongr σ τ).trans (matchLines c (t 0) (r 0))).trans
    (Equiv.prodCongr (number c) (Equiv.refl Bool))
  refine ⟨a,b,⟨s⟩,⟨s'⟩,⟨⟨fun _ ↦ abs_nonneg _,d,?_⟩⟩⟩
  intro v
  rw [s.value, s'.dual.value, ← exp_add, strip_axis, strip_axis]
  apply congrArg exp
  simp only [d, dilation, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
    Equiv.symm_apply_apply]
  exact match_value (t 0) (r 0) (σ v.1,τ v.2)

/-- The radial realization with arbitrary component phases is nonempty. -/
theorem realized (c : ℕ) (t r : Coord 1) (ζ : ℂ) :
    CartanValue c 0 0 t r ζ
      (∫ x, schrodinger (dilation c t r) ζ (vector (2*c*c)) (vector (2*c*c)) x) := by
  obtain ⟨a,b,ha,hb,h⟩ := matching c t r
  exact ⟨a,b,_,_,ζ,1,1,ha,hb,h,by simp,by simp⟩

end BMSZ.Analysis.Vacuum
