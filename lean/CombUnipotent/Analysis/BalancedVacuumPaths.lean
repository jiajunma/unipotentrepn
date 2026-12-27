import CombUnipotent.Analysis.BalancedVacuum

/-!
# From the compact generators to the group character

The input here is a matrix formula for the derived action on arbitrary
Schwartz vectors, tested in the Hilbert completion. It does not prescribe
a character on the Gaussian or any group-level phase.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Oscillator
open Vacuum
open scoped InnerProductSpace

variable {l : ℕ} {G : Type*} [Group G] [TopologicalSpace G] (A : Oscillator G l)

/-- The infinitesimal oscillator formula along a one-parameter subgroup.
The identity is imposed at the origin only. -/
structure Generator (A : Oscillator G l) (p : ℝ → G)
    (M : Matrix (Fin l) (Fin l) ℂ) : Prop where
  zero : p 0 = 1
  add : ∀ s t, p (s+t) = p s * p t
  derived : ∀ u v : Model l,
    HasDerivAt (fun s ↦ pairing ((A.atPoint (p s)).op u) v) (pairing (weyl M u) v) 0

namespace Generator
variable {A} {p : ℝ → G} {M : Matrix (Fin l) (Fin l) ℂ}

/-- The weak formula follows from a strong L² derivative at the identity. -/
theorem of_strong (h₀ : p 0 = 1) (h₁ : ∀ s t, p (s+t) = p s * p t)
    (h : ∀ u, HasDerivAt (fun t ↦ wave ((A.atPoint (p t)).op u)) (wave (weyl M u)) 0) :
    A.Generator p M := by
  refine ⟨h₀, h₁, fun u v ↦ ?_⟩
  simp_rw [pairing_wave]
  exact ((innerSL ℂ (wave v)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ (h u)

theorem translate (P : A.Generator p M) (u v : Model l) (t : ℝ) :
    HasDerivAt (fun s ↦ pairing ((A.atPoint (p s)).op u) v)
      (pairing ((A.atPoint (p t)).op (weyl M u)) v) t := by
  obtain ⟨w, rfl⟩ := (A.atPoint (p t)).op.surjective v
  have hz := P.derived u w
  rw [← sub_self t] at hz
  have hd := hz.scomp (h := fun x ↦ x-t) t ((hasDerivAt_id' t).sub_const t)
  have he (s : ℝ) : pairing ((A.atPoint (p s)).op u) ((A.atPoint (p t)).op w) =
      pairing ((A.atPoint (p (s-t))).op u) w := by
    have hs : p s = p t * p (s-t) := by rw [← P.add]; congr 1; ring
    rw [hs, A.mul, (A.atPoint (p t)).iso]
  simp_rw [he, (A.atPoint (p t)).iso]
  simpa only [Function.comp_def, one_mul, one_smul, sub_self] using hd

theorem fixed (P : A.Generator p M) (hM : M.trace = 0) (t : ℝ) :
    (A.atPoint (p t)).op (vector l) = vector l := by
  apply pairing_eq
  intro w
  let f (s : ℝ) := pairing ((A.atPoint (p s)).op (vector l)) w
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have h := P.translate (vector l) w s
    rw [weyl_vacuum, hM, neg_zero, zero_div, zero_smul, map_zero, pairing_wave,
      map_zero, inner_zero_right] at h
    exact h
  have he := is_const_of_deriv_eq_zero (f := f) (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simpa only [f, P.zero, A.one] using he

end Generator

/-- No closure or connectedness is needed once the compact subgroup
is generated algebraically by the chosen one-parameter subgroups. -/
def stabilizer : Subgroup G where
  carrier := {g | (A.atPoint g).op (vector l) = vector l}
  one_mem' := A.one _
  mul_mem' {g h} hg hh := by
    change (A.atPoint (g*h)).op (vector l) = vector l
    rw [A.mul, show (A.atPoint h).op (vector l) = vector l from hh]
    exact hg
  inv_mem' {g} hg := by
    change (A.atPoint g⁻¹).op (vector l) = vector l
    have h := A.mul g⁻¹ g (vector l)
    rw [show (A.atPoint g).op (vector l) = vector l from hg, inv_mul_cancel, A.one] at h
    exact h.symm

theorem generated {U : Subgroup G} {s : Set G} (hs : U ≤ Subgroup.closure s)
    (h : ∀ g ∈ s, ∃ p M, A.Generator p M ∧ M.trace = 0 ∧ g = p 1) :
    ∀ k : U, (A.atPoint k).op (vector l) = vector l := by
  have hsub : Subgroup.closure s ≤ A.stabilizer := by
    refine (Subgroup.closure_le _).mpr ?_
    intro g hg
    obtain ⟨p,M,hp,hM,rfl⟩ := h g hg
    exact hp.fixed hM 1
  exact fun k ↦ hsub (hs k.property)

end BMSZ.Analysis.Heisenberg.Oscillator
