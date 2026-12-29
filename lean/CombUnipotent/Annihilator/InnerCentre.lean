import CombUnipotent.Annihilator.Adjoint

/-! # All compact components act trivially on the enveloping centre -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Polynomial Module
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R]

theorem AdPath.constant {x u v : R} (h : AdPath x u v) (e : x*u = u*x) : v = u := by
  obtain ⟨p,h₀,rfl,hp⟩ := h
  have hc (n : ℕ) : p.coeff n = (C u).coeff n := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      have he := (recurrence x p).mp hp n
      rw [ih] at he
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      have hz : ((n : ℂ) + 1) • p.coeff (n+1) = 0 := by
        rw [he]
        cases n <;> simp [e]
      rw [coeff_C_succ]
      exact (smul_eq_zero.mp hz).resolve_left hn
  rw [Polynomial.ext hc,eval_C]

theorem AdSteps.central {l : List R} {v : R} {z : Subalgebra.center ℂ R}
    (h : AdSteps l z.val v) : v = z.val := by
  induction l generalizing v with
  | nil => exact (show z.val = v from h).symm
  | cons x l ih =>
    obtain ⟨u,f,g⟩ := h
    rw [ih f] at g
    exact g.constant (Subalgebra.mem_center_iff.mp z.prop _)

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D}

theorem LieData.innerCentre {a : Module.End ℂ D.L} (t : D.U ≃ₐ[ℂ] D.U)
    (h : D.Inner a) (ht : ∀ X, t (D.gen X) = D.gen (a X))
    (z : Subalgebra.center ℂ D.U) : t z.val = z.val := by
  obtain ⟨l,hn,rfl⟩ := h
  suffices ∀ u, AdSteps (l.map fun p ↦ D.gen p.1) u (t u) from (this z.val).central
  intro u
  have hs : u ∈ Algebra.adjoin ℂ (Set.range D.gen) := by
    rw [show Algebra.adjoin ℂ (Set.range D.gen) = ⊤ from enveloping_generated D.L]
    trivial
  induction hs using Algebra.adjoin_induction with
  | mem r hr =>
    obtain ⟨x,rfl⟩ := hr
    rw [ht]
    exact D.gen_steps l hn x
  | algebraMap c => rw [AlgEquiv.commutes]; exact AdSteps.scalar _ c
  | add r s _ _ ih jh => rw [map_add]; exact ih.add jh
  | mul r s _ _ ih jh => rw [map_mul]; exact ih.mul jh

theorem HarishChandraClass.central (h : HarishChandraClass F) (g : A.G)
    (z : Subalgebra.center ℂ D.U) : F.twist g z.val = z.val :=
  LieData.innerCentre _ (h.inner g) (F.on_gen g) z

theorem HCModule.central {S : RealSetting F} (X : HCModule S)
    (k : S.K.G) (z : Subalgebra.center ℂ D.U) (v : X.M.V) :
    X.action k (X.M.d z.val v) = X.M.d z.val (X.action k v) := by
  rw [X.compatible,S.hc.central]

end BMSZ.Counting.Continuation.AV
