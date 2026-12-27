import CombUnipotent.Analysis.SphericalRootsQuotient

/-! # Enumerating the two blocks at the wall, including their normalizations -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real

variable {R : Signature} {n : ℕ} (o : Order R n) (P : Simple R)

namespace Simple

abbrev Indices := Fin P.m ⊕ Fin P.n

def weight : P.Indices → Inventory.Forms R.rank
  | .inl _ => fun t ↦ P.α t
  | .inr _ => fun t ↦ 2 * P.α t

theorem entries (F : Inventory.Forms R.rank → ℤ) :
    (∑ i : P.active o, F (fun t ↦ w o t i.val)) = ∑ j, F (P.weight j) := by
  have h := P.tally_wall o (fun v ↦ F (fun x ↦ -(v (P.reflect x))))
  simp only [Pi.neg_apply,P.involutive,P.reflect_root,neg_neg,mul_neg] at h
  rw [← Finset.sum_filter] at h
  rw [Fintype.sum_sum_type]
  simp only [weight,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← Finset.sum_subtype_eq_sum_filter] at h
  simpa only [Finset.subtype_univ] using h

theorem exists_enum :
    ∃ e : P.active o ≃ P.Indices, ∀ i t, w o t i.val = P.weight (e i) t := by
  obtain ⟨e,he⟩ := match_fibres (fun i : P.active o ↦ fun t ↦ w o t i.val)
    P.weight (P.entries o)
  exact ⟨e,fun i t ↦ congrFun (he i) t⟩

def enum := (P.exists_enum o).choose

theorem entry (i : P.active o) (t : Coord R.rank) :
    w o t i.val = P.weight (P.enum o i) t :=
  (P.exists_enum o).choose_spec i t

def row (c d : ℝ) : P.Indices → Shell.Space P.m P.n →L[ℝ] ℝ
  | .inl j => c • ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _))
  | .inr j => d • ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _))

def fill (c d : ℝ) : Shell.Space P.m P.n →L[ℝ] Coord n :=
  ContinuousLinearMap.pi fun i ↦
    if hi : w o (P.reflect (height R)) i < 0 then P.row c d (P.enum o ⟨i,hi⟩) else 0

theorem fill_entry (c d : ℝ) (x : Shell.Space P.m P.n) (i : P.active o) :
    P.fill o c d x i.val = P.row c d (P.enum o i) x := by
  change (if hi : w o (P.reflect (height R)) i.val < 0 then
    P.row c d (P.enum o ⟨i.val,hi⟩) else 0) x = _
  rw [dite_eq_left i.property]

theorem fill_scale (c d : ℝ) (t : Coord R.rank) (x : Shell.Space P.m P.n) :
    dilate (w o t) (P.fill o c d x) = P.fill o c d (Shell.shrink (P.α t) x) := by
  funext i
  by_cases hi : w o (P.reflect (height R)) i < 0
  · let j : P.active o := ⟨i,hi⟩
    change exp (-w o t j.val) * P.fill o c d x j.val = P.fill o c d _ j.val
    rw [P.entry o j t,P.fill_entry,P.fill_entry]
    cases P.enum o j with
    | inl a =>
      change exp (-P.α t) * (c * x.1 a) = c * (exp (-P.α t) * x.1 a)
      ring
    | inr a =>
      change exp (-(2 * P.α t)) * (d * x.2 a) = d * (exp (-(2 * P.α t)) * x.2 a)
      ring
  have hz (y : Shell.Space P.m P.n) : P.fill o c d y i = 0 := by
    change (if hi : w o (P.reflect (height R)) i < 0 then
      P.row c d (P.enum o ⟨i,hi⟩) else 0) y = _
    rw [dite_eq_right hi]
    rfl
  rw [dilate,hz,hz,mul_zero]

theorem fill_inj {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    Function.Injective (P.fill o c d) := by
  intro x y h
  have he (a : P.Indices) : P.row c d a x = P.row c d a y := by
    obtain ⟨i,rfl⟩ := (P.enum o).surjective a
    rw [← P.fill_entry,← P.fill_entry,h]
  exact Prod.ext (funext fun i ↦ mul_left_cancel₀ hc (he (.inl i)))
    (funext fun j ↦ mul_left_cancel₀ hd (he (.inr j)))

def block {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) : Block o P :=
  ⟨P.fill o c d,P.fill_inj o hc hd,P.fill_scale o c d⟩

end Simple
end BMSZ.Analysis.Positive.ClassicalRoots
