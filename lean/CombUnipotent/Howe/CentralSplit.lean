import CombUnipotent.Howe.CentralSpan

/-! # Direct decomposition into central elements and brackets -/

noncomputable section
namespace BMSZ.Theory.CentralTrace
open Paper.JAMS Paper.JAMS.AdjointSpace UniversalEnvelopingAlgebra
open scoped Classical InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing
variable {L U : Type} [Ring U] [Algebra ℂ U] {g : L → U} {d : L → L}

variable (hg : Algebra.adjoin ℂ (Set.range g) = ⊤) (hr : ∀ u, Realized g d u)

include hr

theorem orthogonal_rep {v : U} (h : v ∈ brackets g) :
    ∃ (P : Model g d) (w : P.V), P.q w = v ∧
      ∀ y, (∀ x, P.d x y = 0) → inner ℂ w y = 0 := by
  unfold brackets at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,u,rfl⟩ := h
    obtain ⟨P,w,rfl⟩ := hr u
    exact ⟨P,P.d x w,P.equiv x w,fun y hy ↦ by rw [P.adj,hy,inner_zero_right]⟩
  | zero =>
    exact ⟨scalarModel g d,0,map_zero _,fun _ _ ↦ inner_zero_left _⟩
  | add _ _ _ _ hv hw =>
    obtain ⟨P,v,rfl,h⟩ := hv
    obtain ⟨Q,w,rfl,k⟩ := hw
    refine ⟨sumModel P Q,WithLp.toLp 2 (v,w),rfl,fun y hy ↦ ?_⟩
    change inner ℂ v y.ofLp.1 + inner ℂ w y.ofLp.2 = 0
    exact (congrArg₂ (· + ·) (h y.ofLp.1 (fun x ↦ congrArg (fun a ↦ a.ofLp.1) (hy x)))
      (k y.ofLp.2 (fun x ↦ congrArg (fun a ↦ a.ofLp.2) (hy x)))).trans (zero_add _)
  | smul c _ _ hu =>
    obtain ⟨P,w,rfl,h⟩ := hu
    exact ⟨P,c • w,map_smul _ _ _,fun y hy ↦ by rw [inner_smul_left,h _ hy,mul_zero]⟩

theorem disjoint_brackets {v : U} (h : v ∈ brackets g) (e : v ∈ Subalgebra.center ℂ U) :
    v = 0 := by
  obtain ⟨P,w,rfl,hw⟩ := orthogonal_rep hr h
  exact orthogonal_zero P w hw e

theorem split_unique {u : U} {z t : Subalgebra.center ℂ U}
    (hz : u - z.val ∈ brackets g) (ht : u - t.val ∈ brackets g) : z = t := by
  have h : z.val - t.val ∈ brackets g := by
    simpa only [sub_sub_sub_cancel_left] using (brackets g).sub_mem ht hz
  exact Subtype.ext (sub_eq_zero.mp (disjoint_brackets hr h (z - t).prop))

include hg

theorem split_exists (u : U) : ∃ z : Subalgebra.center ℂ U, u - z.val ∈ brackets g := by
  obtain ⟨P,w,rfl⟩ := hr u
  obtain ⟨y,hy,k⟩ := split_model P hg w
  exact ⟨⟨P.q y,hy⟩,k⟩

end BMSZ.Theory.CentralTrace
