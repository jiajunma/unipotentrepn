import CombUnipotent.Analysis.CartanConjugacyNormalize

/-!
# Compact conjugacy of positive polar factors and KAK coverage
-/

noncomputable section
namespace BMSZ.Analysis.Polar

open RootDensity ClassicalSpace Module

namespace Conjugacy

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {a b : C.realGroup} {p : End ℂ V}

theorem normalized (hp : Compatible a b p)
    (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹)
    (hb : C.inverter * b * C.inverter⁻¹ = b⁻¹)
    (D : Spectrum C p) : Compatible a b (p.comp D.normalize) := by
  have hq := hp.reverse ha hb
  have hg : Compatible a a (gram C p) := by
    constructor
    · exact fun x ↦ by rw [gram,LinearMap.comp_apply,LinearMap.comp_apply,hp.inter,hq.inter]
    · exact fun x ↦ by rw [gram,LinearMap.comp_apply,LinearMap.comp_apply,hp.real,hq.real]
    · exact fun x ↦ by rw [gram,LinearMap.comp_apply,LinearMap.comp_apply,hp.grade,hq.grade]
  constructor
  · intro x
    change p (D.normalize (a.val.toLinearMap x)) = _
    rw [D.commute a.val.toLinearMap hg.inter]
    exact hp.inter _
  · intro x
    rw [LinearMap.comp_apply,D.real hg.real]
    exact hp.real _
  · intro x
    rw [LinearMap.comp_apply,D.commute C.L hg.grade]
    exact hp.grade _

theorem compact_of_isometry (hp : Compatible a b p)
    (hh : ∀ x y, C.h (p x) (p y) = C.h x y) :
    ∃ k : C.realGroup, k.val ∈ C.compactGroup ∧ k * a = b * k := by
  have hi : Function.Injective p := by
    intro x y h
    exact h_ext C (fun z ↦ by rw [← hh x z,← hh y z,h])
  let e := LinearEquiv.ofBijective p ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  have he : e ∈ C.isometryGroup := by
    intro x y
    obtain ⟨v,rfl⟩ := L_surj C x
    obtain ⟨w,rfl⟩ := C.J_surjective y
    change C.B (p (C.L v)) (p (C.J w)) = _
    rw [hp.grade,hp.real]
    exact hh v w
  have hr : e ∈ C.realGroup := ⟨he,fun v ↦ (hp.real v).symm⟩
  exact ⟨⟨e,hr⟩,⟨hr,fun v ↦ (hp.grade v).symm⟩,Subtype.ext (LinearEquiv.ext hp.inter)⟩

theorem compact_conjugate {m : ℕ} (A : PositiveDiagonal a m)
    (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹)
    (hb : C.inverter * b * C.inverter⁻¹ = b⁻¹)
    (hs : Similar a.val.toLinearMap b.val.toLinearMap) :
    ∃ k : C.realGroup, k.val ∈ C.compactGroup ∧ k * a = b * k := by
  obtain ⟨p,hp,hi⟩ := invertible_intertwiner A ha hb hs
  obtain ⟨D⟩ := spectrum C hi
  exact compact_of_isometry (normalized hp ha hb D) D.isometry

omit [FiniteDimensional ℂ V] in
theorem similar_of_spectrum {m n l c z : ℕ} (A : PositiveDiagonal a m)
    (D : PositiveDiagonal b n) {t : Coord l} (s : Weights.Spectrum c z t A.d)
    (d : Weights.Spectrum c z t D.d) : Similar a.val.toLinearMap b.val.toLinearMap := by
  let e := s.enum.trans d.enum.symm
  let q := A.b.equiv D.b e
  refine ⟨q,?_⟩
  suffices q.toLinearMap.comp a.val.toLinearMap = b.val.toLinearMap.comp q.toLinearMap from
    fun x ↦ DFunLike.congr_fun this x
  apply A.b.ext
  intro i
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,A.eigen,map_smul,q,
    Basis.equiv_apply,D.eigen,s.value,d.value,e,Equiv.trans_apply,Equiv.apply_symm_apply]

end Conjugacy

namespace Seed

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} (H : Seed C R)
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)

/-- The defining matrix group has algebraic KAK coverage in any one
regular family of simultaneous Cartan axes. -/
theorem decomposes (hf : R.Fits C) : H.Decomposes M := by
  intro g
  obtain ⟨l,f,hg,_,hi,hd,_⟩ := M.radial g
  obtain ⟨D⟩ := hd 1
  have hb : C.inverter * M.rep (f 1) * C.inverter⁻¹ = (M.rep (f 1))⁻¹ := by
    rw [← M.rep_L, ← map_inv, ← map_mul, ← map_mul, hi, map_inv]
  obtain ⟨t,ht,h₀,⟨s⟩⟩ := D.ordered hb R hf
  let A : PositiveDiagonal (H.axis t) (Module.finrank ℂ V) :=
    ⟨H.D.b,H.weight t,fun _ ↦ Real.exp_pos _,H.scale_basis t⟩
  have u : Weights.Spectrum R.copies R.zeroWeights t A.d :=
    ⟨H.spectrum.enum,fun _ ↦ rfl⟩
  obtain ⟨k,hk,he⟩ := Conjugacy.compact_conjugate A (H.axis_inv t) hb
    (Conjugacy.similar_of_spectrum A D u s)
  let K : M.compact := ⟨M.rep.symm k, by rw [M.mem_compact,M.rep.apply_symm_apply]; exact hk⟩
  have hK : (K:G) * H.radial M t = f 1 * K := by
    apply M.rep.injective
    change M.rep (M.rep.symm k * M.rep.symm (H.axis t)) = M.rep (f 1 * M.rep.symm k)
    simpa only [map_mul,M.rep.apply_symm_apply] using he
  refine ⟨l*K,K⁻¹,t,⟨ht,h₀⟩,?_⟩
  change (l:G) * K * H.radial M t * (K:G)⁻¹ = _
  rw [mul_assoc (l:G),hK,mul_assoc,mul_inv_cancel_right,hg]

end Seed
end BMSZ.Analysis.Polar
