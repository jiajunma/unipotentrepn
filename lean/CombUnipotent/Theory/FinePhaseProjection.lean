import CombUnipotent.Theory.FinePhaseTests

/-! # The blocks of the compact intersection detect the whole Levi quotient -/

noncomputable section

namespace BMSZ.Theory.FinePhase
open Matrix Submodule
open scoped Classical InnerProductSpace RealInnerProductSpace

open BMSZ.Orbit
open GLPrincipal (Factors)
open GLUnitary (Piece)
variable {b : DualPart}
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open GLUnitary (standard project)
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ}

theorem project_one (q : standard b ℝ) (hq : FineExterior.Orth q) (h : project b ℝ q = 1) :
    q = 1 := by
  apply Subtype.ext
  apply Units.ext
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases hij : i = j
  · subst j
    have he := Units.ext_iff.mp (congrFun h i)
    change q.val.val ⟨i,x⟩ ⟨i,y⟩ = (1 : Matrix (Slots b) (Slots b) ℝ) ⟨i,x⟩ ⟨i,y⟩
    have he' : q.val.val ⟨i,x⟩ ⟨i,y⟩ = (1 : Matrix (Piece b i) (Piece b i) ℝ) x y :=
      congrFun (congrFun he x) y
    simpa [Matrix.one_apply] using he'
  · change q.val.val ⟨i,x⟩ ⟨j,y⟩ = (1 : Matrix (Slots b) (Slots b) ℝ) ⟨i,x⟩ ⟨j,y⟩
    rw [hq.off _ _ hij,Matrix.one_apply_ne (fun e ↦ hij (congrArg Sigma.fst e))]

variable (D : Model C G) (F : Frame C n) (e : Fin n ≃ Slots b)

def projection : (D.parabolic F e).comap D.compact.subtype →* Factors b :=
  (project b ℝ).comp (D.compactLevi F e)

theorem orthogonal (h : (D.parabolic F e).comap D.compact.subtype) (i : Fin b.length) :
    (projection D F e h i).valᵀ = (projection D F e h i).inv := by
  change ((D.compactLevi F e h).val.val.blockDiag' i)ᵀ =
    (D.compactLevi F e h).val.inv.blockDiag' i
  rw [← blockDiag'_transpose,D.compactLevi_orth F e h]

theorem reflection (i : Fin b.length) (f : Rot (Piece b i)) :
    ∃ h, projection D F e h = single i f := by
  obtain ⟨q,hq,he⟩ := FineStage.assemble _ (single_orth i f)
  obtain ⟨k,hk⟩ := D.compactLevi_onto F e q hq
  exact ⟨k,(congrArg (project b ℝ) hk).trans he⟩

theorem phase {χ ψ : (D.parabolic F e).comap D.compact.subtype →* ℂ}
    (t : Tests (projection D F e) χ ψ) : χ = ψ :=
  t.equal (reflection D F e) (orthogonal D F e)

end BMSZ.Theory.FinePhase
