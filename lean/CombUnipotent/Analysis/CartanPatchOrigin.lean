import CombUnipotent.Analysis.CartanPatchTransverse

/-!
# Matrix polar integration from a single transverse point

All angular topological input, including injectivity, can be replaced
by a tangent-space spanning check and differentiability at one point.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Seed

open RootDensity Real ClassicalSpace Set MeasureTheory
open scoped ENNReal

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X] [BorelSpace X]
  {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]


def product (H : Seed C R) (M : C.MatrixModel G) (p : X → M.compact × M.compact)
    (x : X × Coord R.rank) := turn M (p x.1) (H.radial M x.2)

/-- The span condition on inverse differences only involves the Lie
algebra in the ambient matrix representation. -/
structure Origin (H : Seed C R) (M : C.MatrixModel G) (X B : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [NormedRing B] [NormedAlgebra ℝ B] where
  p : X → M.compact × M.compact
  measurable : Measurable p
  Ω : Set X
  op : IsOpen Ω
  cont : ContinuousOn p Ω
  o : X
  ho : o ∈ Ω
  v : Coord R.rank
  hv : v ∈ ordered R \ walls R
  m : ℕ
  F : Factors R m (Ω ×ˢ univ) (product H M p) B
  angular : Continuous F.A
  regular : (F.A o).det ≠ 0
  matrix : Continuous F.ρ
  faithful : Function.Injective F.ρ
  span : ∀ g, ∃ w, F.Φ w = F.ρ g - F.ρ g⁻¹
  smooth : ContDiffAt ℝ 1 (F.ρ ∘ product H M p) (o,v)

namespace Origin
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ B] (D : Origin H M X B)
  (hf : R.Fits C) (hn : M.Native)

include hn in
omit [T2Space G] [FiniteDimensional ℝ X] [FiniteDimensional ℝ B] [BorelSpace X]
  [BorelSpace G] in
theorem continuous : ContinuousAt (product H M D.p) (D.o,D.v) := by
  let f := fun x : X × Coord R.rank ↦ (D.p x.1,H.radial M x.2)
  have hu : ContinuousAt (D.p ∘ Prod.fst) ((D.o,D.v) : X × Coord R.rank) :=
    ContinuousAt.comp (f := Prod.fst) (D.cont.continuousAt (D.op.mem_nhds D.ho)) continuousAt_fst
  have ht : ContinuousAt (H.radial M ∘ Prod.snd) ((D.o,D.v) : X × Coord R.rank) :=
    ((H.continuous M hn).comp continuous_snd).continuousAt
  have h : ContinuousAt f (D.o,D.v) := hu.prodMk_nhds ht
  change ContinuousAt (Function.uncurry (turn M) ∘ f) (D.o,D.v)
  exact (turn_cont M).continuousAt.comp h

include hf hn in
omit [T2Space G] [BorelSpace X] [BorelSpace G] in
theorem patch_exists : ∃ A : H.Patch M X, A.p = D.p ∧ A.U ⊆ D.Ω ∧
    ∀ x ∈ A.U, (D.F.A x).det ≠ 0 := by
  have hs := D.F.transverse D.matrix D.faithful D.span
    (show (D.o,D.v) ∈ D.Ω ×ˢ (univ : Set (Coord R.rank)) from ⟨D.ho,mem_univ _⟩)
    D.regular D.hv.2 (D.continuous hn) D.smooth
  obtain ⟨U,hU,hi,hop⟩ := hs
  obtain ⟨W,T,hw,ho,ht,hv,h⟩ := mem_nhds_prod_iff'.mp hU
  have hreg : IsOpen {x | (D.F.A x).det ≠ 0} := isOpen_ne_fun D.angular.matrix_det continuous_const
  obtain ⟨S,hS,ho',hc,hc'⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := D.o)) ((hw.inter D.op).inter hreg)
      (singleton_subset_iff.mpr ⟨⟨ho,D.ho⟩,D.regular⟩)
  have hsub := subset_closure.trans hc
  let J := T ∩ (ordered R \ walls R)
  have hJ : IsOpen J := ht.inter (regular_open R)
  have hv' : D.v ∈ J := ⟨hv,D.hv⟩
  have h' : S ×ˢ J ⊆ U := fun _ hx ↦ h ⟨(hsub hx.1).1.1,hx.2.1⟩
  have hΩ : S ⊆ D.Ω := fun _ hx ↦ (hsub hx).1.2
  refine ⟨{ U := S
            op := hS
            ne := ⟨D.o,singleton_subset_iff.mp ho'⟩
            compact := hc'
            p := D.p
            cont := D.cont.mono hΩ
            v := D.v
            regular := D.hv
            unique := ?_
            opened := ?_ }, rfl, hΩ, fun _ hx ↦ (hsub hx).2⟩
  · intro x hx y hy he
    have h₁ : (x,D.v) ∈ U := h' ⟨hx,hv'⟩
    have h₂ : (y,D.v) ∈ U := h' ⟨hy,hv'⟩
    exact congrArg Prod.fst (hi h₁ h₂ he)
  intro Y hy hy'
  let g := fun k ↦ turn M k (H.radial M D.v)
  have hg : Continuous g := (turn_cont M).comp (continuous_id.prodMk continuous_const)
  have he : {k | ∃ u ∈ Y, turn M (D.p u) (H.radial M D.v) = g k} =
      g ⁻¹' (product H M D.p '' (Y ×ˢ J)) := by
    ext k
    constructor
    · rintro ⟨u,hu,he⟩
      exact ⟨(u,D.v),⟨hu,hv'⟩,he⟩
    · rintro ⟨⟨u,t⟩,⟨hu,ht⟩,he⟩
      have h₁ := congrArg (M.coord R hf) he
      change M.coord R hf (turn M (D.p u) (H.radial M t)) =
        M.coord R hf (turn M k (H.radial M D.v)) at h₁
      rw [coord_turn hf,coord_turn hf,H.coord M hf ht.2.1.1 ht.2.1.2,
        H.coord M hf D.hv.1.1 D.hv.1.2] at h₁
      change t = D.v at h₁
      subst t
      exact ⟨u,hu,he⟩
  rw [he]
  exact (hop (Y ×ˢ J) (fun _ hx ↦ h' ⟨hy hx.1,hx.2⟩) (hy'.prod hJ)).preimage hg

end Origin
end BMSZ.Analysis.Polar.Seed
