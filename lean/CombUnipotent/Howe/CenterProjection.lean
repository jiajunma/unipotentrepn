import CombUnipotent.Howe.CenterGrid

/-!
# Polynomial dependence of triangular projections

The backward functional is adapted to left multiplication in a word.
Commute a negative letter to its right endpoint after applying a linear
functional that kills the polynomial functions. Each bracket gives a
strictly shorter word.
-/

noncomputable section
namespace BMSZ.Howe.CenterTransfer
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.RootDensity Theory Theory.GoodOscillator
open scoped Classical

theorem coordinate_mem (l r : List ℂ) (i : ℕ) :
    (fun t ↦ (l ++ t :: r).getD i 0) ∈ polynomials := by
  induction l generalizing i with
  | nil =>
    cases i with
    | zero => exact variable_mem
    | succ i => exact scalar (r.getD i 0)
  | cons c l ih =>
    cases i with
    | zero => exact scalar c
    | succ i => simpa only [List.cons_append,List.getD_cons_succ] using ih i

variable {B : Type} [Ring B] [Algebra ℂ B] {g : Submodule ℂ B}
  {n : ℕ} {T : Triangle g n} {u : ℂ → List ℂ}

theorem weight_mem (t : T.torus)
    (hu : ∀ i : Fin n, (fun s ↦ (u s).getD i.val 0) ∈ polynomials) :
    (fun s ↦ T.weight (u s) t) ∈ polynomials := by
  let a (i : Fin n) := fun s : ℂ ↦ (u s).getD i.val 0 * T.coordinates t i
  have h : (∑ i : Fin n, a i) ∈ polynomials :=
    Subalgebra.sum_mem _ fun i _ ↦ polynomials.mul_mem (hu i)
      (scalar (T.coordinates t i))
  have e : (fun s ↦ T.weight (u s) t) = ∑ i : Fin n, a i := by
    funext s
    rw [Finset.sum_apply]
    rfl
  exact e.symm ▸ h

def projections (F : ∀ s : ℂ, T.Evaluations (u s)) :
    B →ₗ[ℂ] (ℂ → ℂ) where
  toFun x s := (F s).backward x
  map_add' _ _ := funext fun s ↦ map_add (F s).backward _ _
  map_smul' _ _ := funext fun s ↦ map_smul (F s).backward _ _

theorem projection_mem (h : ∀ x ∈ g, ∀ y ∈ g, x*y-y*x ∈ g)
    (hgen : Algebra.adjoin ℂ (g : Set B) = ⊤)
    (hu : ∀ i : Fin n, (fun s ↦ (u s).getD i.val 0) ∈ polynomials)
    (F : ∀ s : ℂ, T.Evaluations (u s)) (x : B) :
    projections F x ∈ polynomials := by
  have h1 : projections F 1 ∈ polynomials := by
    have : projections F 1 = fun _ ↦ 1 := funext fun s ↦ (F s).second
    rw [this];exact scalar 1
  have hp (p : T.upper) (y : B) : projections F (p.val*y) = 0 :=
    funext fun s ↦ (F s).opposite_pos p y
  have hm (m : T.lower) (y : B) : projections F (y*m.val) = 0 :=
    funext fun s ↦ (F s).opposite_neg m y
  have ht (t : T.torus) (y : B) (hy : projections F y ∈ polynomials) :
      projections F (t.val*y) ∈ polynomials := by
    have he : projections F (t.val*y) =
        (fun s ↦ -T.weight (u s) t + T.rho t) * projections F y := by
      ext s
      change (F s).backward (t.val*y) =
        (-T.weight (u s) t + T.rho t) * (F s).backward y
      rw [(F s).opposite_shift,T.weight_neg]
    rw [he]
    exact polynomials.mul_mem (polynomials.add_mem (polynomials.neg_mem (weight_mem t hu))
      (scalar _)) hy
  have hz (k : ℕ) : ∀ xs : List g, xs.length ≤ k → projections F (prod xs) ∈ polynomials := by
    induction k with
    | zero =>
      intro xs hl
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl),prod_nil]
      exact h1
    | succ k ih =>
      rintro (_ | ⟨z,zs⟩) hlen
      · exact h1
      have hl : zs.length ≤ k := Nat.le_of_succ_le_succ hlen
      obtain ⟨p,m,t,he⟩ := T.decompose z.val z.prop
      rw [prod_cons,he,add_mul,add_mul,map_add,map_add,hp,zero_add]
      refine polynomials.add_mem (detect ?_) (ht t _ (ih zs hl))
      intro q hq
      have hm' (y : B) : (q.comp (projections F)) (y*m.val) = 0 := by
        rw [LinearMap.comp_apply,hm,map_zero]
      have he' := commute_through h (q.comp (projections F)) k (fun us hu ↦ hq (ih us hu))
        ⟨m.val,T.neg m.prop⟩ hm' [] zs (by simpa)
      rw [prod_nil,one_mul] at he'
      exact he'
  apply detect
  intro q hq
  exact zero_of_words hgen (q.comp (projections F)) (fun xs ↦ hq (hz _ xs le_rfl)) x

end BMSZ.Howe.CenterTransfer
