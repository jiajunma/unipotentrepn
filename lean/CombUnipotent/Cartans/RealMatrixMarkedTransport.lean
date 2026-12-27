import CombUnipotent.Cartans.RealMatrixMarkedCartan

/-! # Linear transporters on the original space and the standard orthogonal normalizer -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines
open CartanB.Langlands (Axis N)
open CartanD.Langlands
variable {t s r n : ℕ} {A B G : Type}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {H K : Subgroup (V ≃ₗ[ℂ] V)} [DecidableEq A] [Fintype A]

variable (a : Place C H t s r A) (b : Place C K t s r A)

theorem through_orthogonal {f : V ≃ₗ[ℂ] V} (hf : f ∈ C.realGroup) :
    orthogonal (matrixOf (a.through b f)) := by
  rw [← linear_orthogonal]
  have hb : ∀ x y, C.B (f x) (f y) = C.B x y := hf.1
  have hj : ∀ x, C.J (f x) = f (C.J x) := hf.2
  constructor
  · intro x y
    obtain ⟨u,rfl⟩ := a.P.map.surjective x
    obtain ⟨v,rfl⟩ := a.P.map.surjective y
    rw [Position.through_map,Position.through_map,b.P.B,a.P.B,hb]
  · intro y
    obtain ⟨u,rfl⟩ := a.P.map.surjective y
    rw [← a.P.J,Position.through_map,Position.through_map,← b.P.J,hj]

theorem through_normalizes {f : V ≃ₗ[ℂ] V} (h : Sends C f H K) :
    Normalizes (matrixOf (a.through b f)) :=
  (linear_normalizer _).mp (a.moves b h)

theorem realize_matrix {M : Mat t s r A} (ho : orthogonal M) (hn : Normalizes M) :
    ∃ f : V ≃ₗ[ℂ] V, Sends C f H K ∧ matrixOf (a.through b f) = M := by
  obtain ⟨g,rfl⟩ := linear_exists ho
  let f := a.P.map.trans (g.trans b.P.map.symm)
  have hfg (x : V) : b.P.map (f x) = g (a.P.map x) := b.P.map.apply_symm_apply _
  have he : a.through b f = g := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := a.P.map.surjective y
    rw [Position.through_map,hfg]
  refine ⟨f,a.sends b ?_ ?_,congrArg matrixOf he⟩
  · obtain ⟨hb,hj⟩ := (linear_orthogonal g).mpr ho
    refine ⟨fun x y ↦ ?_,fun x ↦ b.P.map.injective ?_⟩
    · rw [← b.P.B,hfg,hfg,hb,a.P.B]
    · rw [b.P.J,hfg,hfg,a.P.J,hj]
  · rw [he]
    exact (linear_normalizer g).mpr hn

end BMSZ.Counting.RealMatrix.TypeDModel
