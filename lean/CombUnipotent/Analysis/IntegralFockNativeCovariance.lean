import CombUnipotent.Analysis.IntegralFockRealAdjoint

/-! # Covariance follows from the weak differential on the lifted real axes -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Polar.Lie RootDensity SectionTen.Moment SectionTen.Moment.Fock
  SectionTen.Moment.Fock.Schrodinger NormedSpace
open scoped Matrix.Norms.Operator

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel H} {a : Signature}
  (D : Extension G M a) [IsTopologicalGroup G] [T2Space G]
  (hf : (D.cover.proj.ker : Set G).Finite)

theorem trace_adjoint (C : ClassicalSpace V) {g : V ≃ₗ[ℂ] V} (hg : g ∈ C.complexK)
    (z : Coordinate V) :
    (traceDirection C (SectionTen.Moment.conjugate g.symm z)).val =
      g.toLinearMap * (traceDirection C z).val * g.symm.toLinearMap := by
  let A : C.p := ⟨g.conj (traceDirection C z).val,C.conj_mem_p hg (traceDirection C z).prop⟩
  suffices h : traceDirection C (SectionTen.Moment.conjugate g.symm z) = A from
    congrArg C.p.subtype h
  apply sub_eq_zero.mp
  apply (pairing_nondegenerate C).1
  intro B
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  have h := trace_direction C z (C.conj_mem_p (a := g.symm) (C.complexK.inv_mem hg) B.prop)
  refine (trace_direction C _ B.prop).trans (h.symm.trans ?_)
  change LinearMap.trace ℂ V
    ((traceDirection C z).val * (g.symm.toLinearMap * B.val * g.toLinearMap)) =
    LinearMap.trace ℂ V (g.toLinearMap * (traceDirection C z).val * g.symm.toLinearMap * B.val)
  rw [← mul_assoc,LinearMap.trace_mul_comm ℂ _ g.toLinearMap]
  simp only [mul_assoc]

omit [IsTopologicalGroup G] [T2Space G] in
theorem compact_adjoint (k : D.K) (z : Coordinate V) :
    (traceDirection C (SectionTen.Moment.conjugate (D.defining.data.rep (k:G)).val.symm z)).val =
      D.definingOp k * (traceDirection C z).val * D.definingOp (k:G)⁻¹ := by
  have hk := (M.mem_compact _).mp k.property
  have hm : (D.defining.data.rep (k:G)).val ∈ C.complexK := ⟨hk.1.1,hk.2⟩
  refine (trace_adjoint C hm z).trans ?_
  change _ = _ * _ * (M.rep (D.cover.proj (k:G)⁻¹)).val.toLinearMap
  rw [map_inv,map_inv]
  rfl

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {r : G →* (X →L[ℂ] X)} (F : Differential (D.paths hf) r)
  (hc : ∀ x, Continuous fun g ↦ r g x)

include hc in
theorem covariance [IsTopologicalGroup H] [SeparatingDual ℂ X]
    (k : D.K) (z : Coordinate V) (x : X) :
    r (k:G) (F.act z x) =
      F.act (SectionTen.Moment.conjugate (D.defining.data.rep (k:G)).val.symm z) (r k x) := by
  let f := fun i ↦ F.atLine i (r k x)
  obtain ⟨L,hL⟩ := ((vectors C).constr ℂ f).exists_extend
  have h (i) : L (vectors C i).val = F.atLine i (r k x) :=
    (DFunLike.congr_fun hL (vectors C i)).trans ((vectors C).constr_basis ℂ f i)
  have he (i) : r k (F.atLine i x) =
      L (D.definingOp k * (vectors C i).val * D.definingOp (k:G)⁻¹) := by
    obtain ⟨b,hb,hd⟩ := D.adjoint_line hf F hc k i
    rw [hd,← hb,map_sum]
    simp only [map_smul,h]
  have hu (u : Coordinate V) : F.act u (r k x) = L (traceDirection C u).val := by
    rw [Differential.act_apply,← coefficients_sum,map_sum]
    simp only [map_smul,h]
    rfl
  rw [hu,D.compact_adjoint k,← coefficients_sum,Differential.act_apply]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,map_sum,map_smul,he]
  rfl

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
