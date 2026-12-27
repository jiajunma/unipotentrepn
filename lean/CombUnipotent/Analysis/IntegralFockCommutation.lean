import CombUnipotent.Analysis.PositiveProjective
import CombUnipotent.Analysis.SchwartzCharacters

/-! # The two commuting symplectic actions commute on normalized implementers -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Canonical.Action
open Kernel

variable {G : Type*} [Group G] [TopologicalSpace G] {l : ℕ}
  (A : Canonical.Action G l) (S : Implementer l)
  (h : ∀ g x, S.sym ((A.lift g).sym x) = (A.lift g).sym (S.sym x))

private theorem scalar_unique {g : G} {z y : ℂ}
    (e : ∀ u, z • (A.lift g).op (S.op u) = y • (A.lift g).op (S.op u)) : z = y := by
  have hv := e (S.op.symm ((A.lift g).op.symm (Vacuum.vector l)))
  rw [S.op.apply_symm_apply,(A.lift g).op.apply_symm_apply] at hv
  exact smul_left_injective ℂ (vector_nonzero l) hv

include h in
theorem commute (K : Subgroup G) (hd : Determines K)
    (hk : ∀ g ∈ K, (A.lift g).UnitaryFrame) (hs : S.Positive) (g : G) (u : Model l) :
    S.op ((A.lift g).op u) = (A.lift g).op (S.op u) := by
  have e (g : G) : ∃ c : ℂ, ∀ u, S.op ((A.lift g).op u) = c • (A.lift g).op (S.op u) := by
    obtain ⟨c,_,hc⟩ := ((A.lift g).trans S).projective (S.trans (A.lift g)) (h g)
    exact ⟨c,hc⟩
  choose c hc using e
  have one : c 1 = 1 := by
    apply scalar_unique A S (g := 1)
    intro v
    rw [← hc,A.one_op,A.one_op,one_smul]
  have mul (g b : G) : c (g*b) = c g * c b := by
    apply scalar_unique A S (g := g*b)
    intro v
    have hh := hc g ((A.lift b).op v)
    rw [A.phase_spec,map_smul,hc,hc,map_smul,A.phase_spec] at hh
    apply smul_right_injective (Model l) (Circle.coe_ne_zero (A.phase g b))
    refine hh.trans ?_
    simp only [smul_smul]
    congr 1
    ring
  let χ : G →* ℂ := ⟨⟨c,one⟩,mul⟩
  have onK (k) (h' : k ∈ K) : χ k = 1 := by
    have hf := A.fixed k (hk k h')
    apply scalar_unique A S (g := k)
    intro v
    change c k • _ = _
    rw [← hc,one_smul]
    exact ((A.lift k).trans S).unique_pos (S.trans (A.lift k)) (h k)
      (S.pos_left _ hs hf) (S.pos_right _ hs hf) v
  have e' : c g = 1 := hd χ onK g
  rw [hc,e',one_smul]

end BMSZ.Analysis.Heisenberg.Canonical.Action
