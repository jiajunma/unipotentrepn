import CombUnipotent.Analysis.SphericalRootsFinite

/-! # Unitary actions extended from a dense linear model -/

noncomputable section
namespace BMSZ.Analysis.Positive
open scoped InnerProductSpace ComplexConjugate

variable {G E P : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P]

structure Bridge (G E P : Type*) [Group G] [TopologicalSpace G] [AddCommGroup E]
    [Module ℂ E] [NormedAddCommGroup P] [InnerProductSpace ℂ P] where
  embed : E →ₗ[ℂ] P
  dense : DenseRange embed
  op : G → E ≃ₗ[ℂ] E
  one : ∀ u, op 1 u = u
  mul : ∀ g h u, op (g*h) u = op g (op h u)
  norm : ∀ g u, ‖embed (op g u)‖ = ‖embed u‖
  cont : ∀ u, Continuous (fun g ↦ embed (op g u))

namespace Bridge
variable (D : Bridge G E P) [CompleteSpace P]

def unitary (g : G) : P ≃ₗᵢ[ℂ] P :=
  (D.op g).extendOfIsometry D.embed D.embed D.dense D.dense (D.norm g)

theorem unitary_eq (g : G) (u : E) : D.unitary g (D.embed u) = D.embed (D.op g u) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ _

def act : Action G P where
  toFun := D.unitary
  map_one' := by
    ext1 z
    change D.unitary 1 z = z
    refine D.dense.induction ?_ (isClosed_eq (D.unitary 1).continuous continuous_id) z
    rintro _ ⟨x,rfl⟩
    rw [unitary_eq,one]
  map_mul' g h := by
    ext1 z
    change D.unitary (g*h) z = D.unitary g (D.unitary h z)
    refine D.dense.induction ?_ (isClosed_eq (D.unitary (g*h)).continuous
      ((D.unitary g).continuous.comp (D.unitary h).continuous)) z
    rintro _ ⟨x,rfl⟩
    rw [unitary_eq,unitary_eq,unitary_eq,mul]

theorem act_eq (g : G) (u : E) : D.act g (D.embed u) = D.embed (D.op g u) := D.unitary_eq g u

theorem strong (z : P) : Continuous (fun g ↦ D.act g z) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨u,hu⟩ := D.dense.exists_dist_lt z (show 0 < ε/3 by linarith)
  have h : Continuous (fun g ↦ D.act g (D.embed u)) := by
    simp_rw [D.act_eq]
    exact D.cont u
  have hv := Metric.tendsto_nhds.mp (h.tendsto t) (ε/3) (by linarith)
  filter_upwards [hv] with s hs
  refine (dist_triangle4 _ (D.act s (D.embed u)) (D.act t (D.embed u)) _).trans_lt ?_
  rw [(D.act s).isometry.dist_eq,(D.act t).isometry.dist_eq,dist_comm (D.embed u)]
  linarith

theorem coefficient (x y : E) (g : G) :
    coeff D.act (D.embed x) (D.embed y) g = ⟪D.embed x, D.embed (D.op g y)⟫_ℂ :=
  congrArg (inner ℂ (D.embed x)) (D.act_eq g y)

end Bridge
end BMSZ.Analysis.Positive
