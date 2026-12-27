import CombUnipotent.Analysis.CartanJacobianSectionSeed

/-!
# Regular double cosets and one common compact stabilizer
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Seed

open RootDensity Real ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} (H : Seed C R)
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)

omit [FiniteDimensional ℂ V] in
theorem axis_additive (u v) : H.axis (u + v) = H.axis u * H.axis v := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  exact H.scale_add u v

omit [FiniteDimensional ℂ V] in
theorem centralizer (u : Coord R.rank) (hr : u ∉ walls R)
    (k : C.realGroup) (hk : Commute (H.axis u * H.axis u) k) (v : Coord R.rank) :
    Commute (H.axis v) k := by
  rw [← H.axis_additive] at hk
  change H.axis v * k = k * H.axis v
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply H.D.b.ext
  intro i
  change H.scale v (k.val (H.D.b i)) = k.val (H.scale v (H.D.b i))
  rw [H.scale_basis,map_smul]
  have h := congrArg (fun x : C.realGroup ↦ x.val (H.D.b i)) hk.eq
  change H.scale (u + u) (k.val (H.D.b i)) = k.val (H.scale (u+u) (H.D.b i)) at h
  rw [H.scale_basis,map_smul] at h
  refine transport_eigen H.D.b (H.scale (u+u)) (H.scale v)
    (fun j ↦ (H.weight (u+u) j : ℂ)) (fun j ↦ (H.weight v j : ℂ))
    (H.scale_basis _) (H.scale_basis _) ?_ h
  intro j hj
  have he := Real.exp_injective (Complex.ofReal_injective hj)
  rw [axis_add,axis_add] at he
  unfold weight
  rw [axis_eq hr (show Weights.axis u (H.spectrum.enum i) =
      Weights.axis u (H.spectrum.enum j) by linarith) v]

def radial (u : Coord R.rank) : G := M.rep.symm (H.axis u)

omit [FiniteDimensional ℂ V] in
theorem singular (u : Coord R.rank) : M.Singular R (H.radial M u) u := by
  let D : PositiveDiagonal (H.axis u) (Module.finrank ℂ V) :=
    ⟨H.D.b,H.weight u,fun _ ↦ Real.exp_pos _,H.scale_basis u⟩
  refine ⟨_,D,?_,⟨H.spectrum.enum,fun _ ↦ rfl⟩⟩
  rw [radial,M.rep.apply_symm_apply]
  exact (show C.polarGram (H.axis u) = _ from by
    simpa only [one_mul] using polarGram_of_compact (k := 1)
      (C.compactGroup.one_mem) (H.axis_inv u)).symm

theorem coord (hf : R.Fits C) {u : Coord R.rank} (ho : Antitone u) (hp : ∀ i, 0 ≤ u i) :
    M.coord R hf (H.radial M u) = u :=
  ((H.singular M u).ordered_eq ho hp hf).symm

omit [FiniteDimensional ℂ V] in
theorem scalar (x : V) (f : V →ₗ[ℂ] ℂ) :
    Continuous fun u ↦ f (H.scale u x) := by
  rw [← H.D.b.sum_repr x]
  simp only [map_sum,map_smul,H.scale_basis,smul_eq_mul,weight]
  apply continuous_finsetSum
  intro k _
  have h : Continuous (fun u ↦ Weights.axis u (H.spectrum.enum k)) := by
    rcases H.spectrum.enum k with ⟨l,d,(_|_)⟩|l <;> simp [Weights.axis,Weights.pm] <;> fun_prop
  exact continuous_const.mul (h.rexp.ofReal.mul continuous_const)

theorem continuous (hn : M.Native) : Continuous (H.radial M) := by
  apply hn.continuous_iff.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [Function.comp_apply, MatrixModel.matrix, LinearMap.toMatrix_apply,
    LinearEquiv.coe_toLinearMap,radial,M.rep.apply_symm_apply]
  exact H.scalar (C.polarBasis j) (C.polarBasis.coord i)

omit [FiniteDimensional ℂ V] in
theorem gram (l r : M.compact) (u : Coord R.rank) :
    C.polarGram (M.rep ((l:G) * H.radial M u * r)) =
      (M.rep r)⁻¹ * (H.axis u * H.axis u) * M.rep r := by
  have h : C.inverter * M.rep r = M.rep r * C.inverter :=
    Subtype.ext (LinearEquiv.ext ((M.mem_compact r).mp r.property).2)
  have he : C.inverter⁻¹ * (M.rep r)⁻¹ = (M.rep r)⁻¹ * C.inverter⁻¹ := by
    rw [← mul_inv_rev,← mul_inv_rev,h]
  have hp : C.polarGram (M.rep ((l:G) * H.radial M u * r)) =
      (M.rep r)⁻¹ * C.polarGram (M.rep ((l:G) * H.radial M u)) * M.rep r := by
    simp only [polarGram,map_mul,mul_inv_rev]
    rw [← mul_assoc C.inverter⁻¹, he]
    simp [mul_assoc]
  rw [hp,map_mul,radial,M.rep.apply_symm_apply,
    polarGram_of_compact ((M.mem_compact l).mp l.property) (H.axis_inv u)]

omit [FiniteDimensional ℂ V] in
theorem same_orbit {l r l' r' : M.compact} (u : Coord R.rank) (hr : u ∉ walls R)
    (he : (l:G) * H.radial M u * r = (l':G) * H.radial M u * r') :
    ∀ v, (l:G) * H.radial M v * r = (l':G) * H.radial M v * r' := by
  have hp := congrArg (fun g ↦ C.polarGram (M.rep g)) he
  rw [H.gram,H.gram] at hp
  have hc : Commute (H.axis u * H.axis u) (M.rep r * (M.rep r')⁻¹) := by
    have hh := congrArg (fun x ↦ M.rep r * x * (M.rep r')⁻¹) hp
    simp only [← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] at hh
    simpa only [Commute,SemiconjBy,mul_assoc] using hh
  let k : G := (r:G) * (r':G)⁻¹
  have hm (v) : H.radial M v * k = k * H.radial M v := by
    apply M.rep.injective
    simp only [radial,k,map_mul,map_inv,M.rep.apply_symm_apply]
    exact H.centralizer u hr _ hc v
  have hl : (l:G) * k = l' := by
    apply mul_right_cancel (b := H.radial M u)
    rw [mul_assoc,← hm,← mul_assoc]
    change (l:G) * _ * ((r:G) * (r':G)⁻¹) = _
    rw [← mul_assoc,he,mul_inv_cancel_right]
  intro v
  rw [← hl,mul_assoc (l:G) k,← hm]
  simp [k,mul_assoc]

end BMSZ.Analysis.Polar.Seed
