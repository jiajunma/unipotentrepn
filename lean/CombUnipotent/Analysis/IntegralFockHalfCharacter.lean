import CombUnipotent.Analysis.IntegralFockHalfSign

/-! # Automatic continuity of the compact determinant line on a finite cover -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic Symplectic.Two ClassicalSpace
  SectionTen.Moment.Fock.Schrodinger

variable {G K : Type*} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel K} {a : Signature}
  (X : Extension G M a) [IsTopologicalGroup G] [T2Space G]
open OrthogonalSum

omit [IsTopologicalGroup G] [T2Space G] in
theorem continuous_gradeDet : Continuous (gradeDet X.defining) := by
  let L := LinearMap.toMatrix C.polarBasis C.polarBasis
  have h (g) : gradeDet X.defining g =
      (M.matrix (X.cover.proj g) * L (plus C) + L (OrthogonalSum.minus C)).det := by
    change LinearMap.det ((M.rep (X.cover.proj g)).val.toLinearMap.comp (plus C) + OrthogonalSum.minus C) = _
    rw [← LinearMap.det_toMatrix C.polarBasis,map_add,LinearMap.toMatrix_comp C.polarBasis C.polarBasis C.polarBasis]
    rfl
  have hm := X.native.continuous.comp X.cover.cont
  rw [show gradeDet X.defining = _ from funext h]
  exact ((hm.mul continuous_const).add continuous_const).matrix_det

variable (hf : (X.cover.proj.ker : Set G).Finite) (A : CompactLine X.defining)

include hf in
theorem continuous_active (hu : unitaryGrade a.kind) :
    Continuous (fun k : Kernel.compact X.defining.data.rep ↦ A.value k.val) := by
  by_cases ht : a.kind = .M
  · let K' := Kernel.compact X.defining.data.rep
    have : Finite X.defining.data.rep.ker := X.finite_defining hf
    have : CompactSpace K' := X.compact
    let f : X.defining.data.rep.ker × K' → K' := fun p ↦
      ⟨p.1.val * (p.2.val*p.2.val),K'.mul_mem (ker_compact (MonoidHom.mem_ker.mp p.1.property))
        (K'.mul_mem p.2.property p.2.property)⟩
    have hc : Continuous f := by unfold f; fun_prop
    have hs : Function.Surjective f := by
      intro k
      obtain ⟨z,u,hz,hk,he⟩ := A.square_deck hu X.defining_surj k.property
      exact ⟨(⟨z,MonoidHom.mem_ker.mpr hz⟩,⟨u,hk⟩),Subtype.ext he.symm⟩
    apply (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.mpr
    have h₁ : Continuous (fun z : X.defining.data.rep.ker ↦ A.value z.val) :=
      continuous_of_discreteTopology
    have h₂ : Continuous (fun k : K' ↦ gradeDet X.defining k.val) :=
      X.continuous_gradeDet.comp continuous_subtypeVal
    refine ((h₁.comp continuous_fst).mul (h₂.comp continuous_snd)).congr ?_
    rintro ⟨z,k⟩
    change A.value z.val * gradeDet X.defining k.val = A.value (z.val * (k.val*k.val))
    rw [A.mul _ (ker_compact (MonoidHom.mem_ker.mp z.property)) _ (K'.mul_mem k.property k.property),
      A.mul _ k.property _ k.property,← sq,A.square ht _ k.property]
  have h : a.kind = .C ∨ a.kind = .Dstar := hu.imp_right (fun e ↦ e.resolve_left ht)
  exact (X.continuous_gradeDet.comp continuous_subtypeVal).congr
    fun k ↦ (A.det h _ k.property).symm

def line_power (v : ℤ) : Kernel.compact X.defining.data.rep →* ℂ where
  toFun k := A.value k.val ^ v
  map_one' := by change A.value 1 ^ v = _; rw [A.one,one_zpow]
  map_mul' k b := by rw [Subgroup.coe_mul,A.mul _ k.property _ b.property,mul_zpow]

include hf in
theorem continuous_line_power (hu : unitaryGrade a.kind) (v : ℤ) :
    Continuous (X.line_power A v) :=
  (X.continuous_active hf A hu).zpow₀ v (fun k ↦ Or.inl (A.ne k.property))

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
