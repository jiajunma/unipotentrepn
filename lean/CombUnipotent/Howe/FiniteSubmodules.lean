import CombUnipotent.Howe.FiniteImage
import CombUnipotent.Theory.GoodIntegralGeneratedCoordinates

/-!
# Chain conditions for the same compact-finite vectors

The compact and Lie invariance conditions are checked on the actual
image subspace. Every individual noncompact axis is the operator of
some trace coordinate even in the presence of redundant coordinates.
-/

noncomputable section
namespace BMSZ.AC.RealizesFinite
open Module Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment Cycle.Stabilizer.SquareRoot PolynomialImage
open Theory.GoodIntegral.Generation

variable {S : ClassicalGroup} {E X : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup X] [Module ℂ X]
  {π : S.G →* (E →L[ℂ] E)} {n : ℤ} {d : S.CoverData}
  {M N : HC (cover S.space S.sig.kind n) X} {j : X →ₗ[ℂ] E}

variable (hj : RealizesFinite d π M j)

include hj

theorem direction [SeparatingDual ℂ E] (D : Differential (S.native.paths d.finite) π)
    (u : Coordinate S.V) (x : X) : j (M.D (HC.direction S.space u) x) = D.act u (j x) := by
  obtain ⟨B,hB⟩ := hj.derivative
  rw [hB]
  exact B.intertwines_act (ContinuousLinearMap.id ℂ E) (fun _ _ ↦ rfl) D u (j x)

theorem map_stable [SeparatingDual ℂ E] (D : Differential (S.native.paths d.finite) π)
    {U : Submodule ℂ X} (hU : M.Invariant U) :
    HarishChandra.Stable (π := π) S.native.K.subtype D (U.map j) := by
  refine ⟨?_,?_,?_⟩
  · change U.map j ≤ FinitePart S π
    rw [← hj.image]
    exact LinearMap.map_le_range
  · rintro k _ ⟨x,hx,rfl⟩
    exact ⟨_,hU.1 _ x hx,hj.compact k x⟩
  rintro i _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu⟩ := line_coordinate d D i
  exact ⟨_,hU.2 _ x hx,(hj.direction D u x).trans (DFunLike.congr_fun hu _)⟩

theorem invariant_iff [SeparatingDual ℂ E] (hs : Sheet (cover S.space S.sig.kind n))
    (D : Differential (S.native.paths d.finite) π) (U : Submodule ℂ X) :
    M.Invariant U ↔ HarishChandra.Stable (π := π) S.native.K.subtype D (U.map j) := by
  refine ⟨hj.map_stable D,fun h ↦ M.stable_directions hs U ?_ ?_⟩
  · intro z x hx
    obtain ⟨k,hk⟩ := lift_onto d n z
    obtain ⟨v,hv,he⟩ := h.2.1 k _ (Submodule.mem_map_of_mem hx)
    rw [← hk,← hj.injective (he.trans (hj.compact k x).symm)]
    exact hv
  intro u x hx
  have hh : D.act u (j x) ∈ U.map j := by
    rw [Differential.act_apply]
    exact (U.map j).sum_mem fun i _ ↦ (U.map j).smul_mem _
      (h.2.2 i _ (Submodule.mem_map_of_mem hx))
  obtain ⟨y,hy,he⟩ := hh
  rwa [← hj.injective (he.trans (hj.direction D u x).symm)]

theorem length (h : CasselmanWallach d π) : M.FiniteLength := by
  have := h.poly
  have := h.separated
  have := separating (X := E)
  obtain ⟨D,hd⟩ := h.length
  let f : M.Parts → HarishChandra.Parts (π := π) S.native.K.subtype D :=
    fun U ↦ ⟨U.val.map j,hj.map_stable D U.prop⟩
  have hf : StrictMono f := fun U W e ↦
    (Submodule.map_strictMono_of_injective hj.injective) (show U.val < W.val from e)
  exact ⟨Subrelation.wf (fun {U V} (e : U > V) ↦ hf e) (InvImage.wf f hd.acc),
    Subrelation.wf (fun {U V} (e : U < V) ↦ hf e) (InvImage.wf f hd.dcc)⟩

end BMSZ.AC.RealizesFinite
