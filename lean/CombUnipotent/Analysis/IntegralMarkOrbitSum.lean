import CombUnipotent.Analysis.IntegralMarkOrbitDiagram

/-! # Grading-preserving linear isomorphisms and orthogonal sums -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

def size (x : Module.End ℂ V) : Signs :=
  (finrank ℂ (x.eigenspace 1),finrank ℂ (x.eigenspace (-1)))

omit [FiniteDimensional ℂ V] in
theorem split (h : ∀ v, x (x v) = v) :
    IsCompl (x.eigenspace 1) (x.eigenspace (-1)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hv hw
    rw [Module.End.mem_eigenspace_iff, one_smul] at hv
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hw
    have hz : (2:ℂ) • v = 0 := by
      rw [two_smul]
      exact (congrArg (· + v) (hv.symm.trans hw)).trans (neg_add_cancel v)
    exact (smul_eq_zero.mp hz).resolve_left two_ne_zero
  rw [Submodule.codisjoint_iff_exists_add_eq]
  intro v
  refine ⟨(2 : ℂ)⁻¹ • (v + x v), (2 : ℂ)⁻¹ • (v - x v), ?_, ?_, ?_⟩
  · apply (x.eigenspace 1).smul_mem
    rw [Module.End.mem_eigenspace_iff, map_add, h, one_smul, add_comm]
  · apply (x.eigenspace (-1)).smul_mem
    rw [Module.End.mem_eigenspace_iff, map_sub, h, neg_one_smul, neg_sub]
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

theorem linear_iso (hx : ∀ v, x (x v) = v) (hy : ∀ w, y (y w) = w)
    (hd : size x = size y) : ∃ i : V ≃ₗ[ℂ] W, ∀ v, y (i v) = i (x v) := by
  let l := LinearEquiv.ofFinrankEq _ _ (Prod.mk.inj hd).1
  let r := LinearEquiv.ofFinrankEq _ _ (Prod.mk.inj hd).2
  let p := Submodule.prodEquivOfIsCompl _ _ (split hx)
  let q := Submodule.prodEquivOfIsCompl _ _ (split hy)
  let i := p.symm.trans ((l.prodCongr r).trans q)
  have hi (a : x.eigenspace 1) (b : x.eigenspace (-1)) :
      i (p (a,b)) = (l a).val + (r b).val := by
    change q ((l.prodCongr r) (p.symm (p (a,b)))) = _
    rw [p.symm_apply_apply]
    rfl
  refine ⟨i,fun v ↦ ?_⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := p.surjective v
  have he : x (p (a,b)) = p (a,-b) := by
    change x (a.val + b.val) = a.val + -b.val
    rw [map_add,Module.End.mem_eigenspace_iff.mp a.prop,
      Module.End.mem_eigenspace_iff.mp b.prop,one_smul,neg_one_smul]
  rw [hi,he,hi,map_add,Module.End.mem_eigenspace_iff.mp (l a).prop,
    Module.End.mem_eigenspace_iff.mp (r b).prop,one_smul,neg_one_smul,map_neg]
  rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
def split_grade (x : Module.End ℂ V) (y : Module.End ℂ W) (a : ℂ) :
    Module.End.eigenspace (x.prodMap y) a ≃ₗ[ℂ] (x.eigenspace a × y.eigenspace a) where
  toFun v :=
    let h := Module.End.mem_eigenspace_iff.mp v.prop
    (⟨v.val.1,Module.End.mem_eigenspace_iff.mpr (congrArg Prod.fst h)⟩,
      ⟨v.val.2,Module.End.mem_eigenspace_iff.mpr (congrArg Prod.snd h)⟩)
  invFun p := ⟨(p.1.val,p.2.val),Module.End.mem_eigenspace_iff.mpr
    (Prod.ext (Module.End.mem_eigenspace_iff.mp p.1.prop)
      (Module.End.mem_eigenspace_iff.mp p.2.prop))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem size_prod (x : Module.End ℂ V) (y : Module.End ℂ W) :
    size (x.prodMap y) = size x + size y := by
  rw [size,(split_grade x y 1).finrank_eq,(split_grade x y (-1)).finrank_eq,
    Module.finrank_prod,Module.finrank_prod]
  rfl

theorem size_quotient (hx : x ∈ C.p) (hn : IsNilpotent x) (hF : Fits C x F) :
    size (C.descentGrading hx) = sig F.unmark.tail := by
  rw [size,(C.quotientGradeEquiv hx 1).finrank_eq,(C.quotientGradeEquiv hx (-1)).finrank_eq]
  exact first_dims hx hn hF

end BMSZ.ClassicalSpace.PolarOrbit.Graded
