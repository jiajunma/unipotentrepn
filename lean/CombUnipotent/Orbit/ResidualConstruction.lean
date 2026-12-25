import CombUnipotent.Orbit.BalancedSpace
import CombUnipotent.Orbit.CornerConstruction

/-! # Constructing all remaining kernels in (A.11) -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap Analysis Hermitian SYD
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {N : Module.End ℂ V} {s : Kind} {l k : ℕ} {z : Signs}

namespace RealElement
variable (hn : RealElement C N)

theorem rad_eq {F : Submodule ℂ V} (hj : JSquare (quaternionic s) C.J) (hf : Stable C.J F) :
    (hn.form 0).rad F = radical C.B F := by
  ext x
  rw [radical,Hermitian.rad,Submodule.mem_inf,Submodule.mem_inf,hn.in_perp,
    pow_zero,one_apply_eq_self,BilinForm.mem_orthogonal_iff]
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · intro h y hy
    obtain ⟨v,rfl⟩ := C.J_surjective y
    exact reflexive C _ _ (h v ((hj.mem_iff hf v).mp hy))
  · intro h y hy
    exact reflexive C _ _ (h _ (hf _ hy))

variable [FiniteDimensional ℂ V]

theorem choose_residual (hs : RowType C s 0) (he : N^l = 0)
    (hp : Permitted s k (hn.read l)) (hz : z ∈ choices s k (hn.read l))
    (hk : ¬ rows (hn.read l) ≤ k) :
    ∃ F : Submodule ℂ V, F ≤ ker N ∧ Stable C.J F ∧
      Disjoint (radical C.B (ker N)) F ∧ RegularForm (orthogonal s) C.B F ∧
      finrank ℂ (ker N) = k + finrank ℂ F ∧
      (oddFree s → (hn.form 0).indices F = z) := by
  have hj : JSquare (quaternionic s) C.J := JSquare.of_classical hs.square
  have hK : Stable C.J (ker N) := by simpa using hn.stable_ker 1
  have hrow : rows (hn.read l) = finrank ℂ (ker N) := by
    rw [← first_cols,(hn.read_columns he).first_eq]
  by_cases ho : oddFree s
  · rw [choices] at hz
    simp only [hk,ho,↓reduceIte,mem_splits] at hz
    obtain ⟨hm,hb,hq⟩ := hz
    have hh : hd (hn.read l) = (hn.form 0).indices (ker N) := by
      rw [← value_zero,hn.read_value he,RealElement.pair,zero_add,pow_one]
    rw [hh] at hb
    have hJ (x y : V) : (hn.form 0).B (C.J x) (C.J y) = conj ((hn.form 0).B x y) := by
      rw [hn.form_J,hs.dot,ite_eq_left ho,one_mul]
    obtain ⟨F,hf,hF,hfd,hsg,hr⟩ := choose_signature hj hK hJ hb hq
    rw [hn.rad_eq hj hF] at hr
    refine ⟨F,hf,hF,?_,.inl (BilinForm.nondegenerate_restrict_of_disjoint_orthogonal C.B
      (reflexive C) (disjoint_iff.mpr hr)),by omega,fun _ ↦ hsg⟩
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    have h : x ∈ radical C.B F := ⟨hy,BilinForm.orthogonal_le hf hx.2⟩
    rw [hr] at h
    exact h
  · have hJ (x : V) : (hn.form 0).val (C.J x) = -(hn.form 0).val x := by
      rw [Hermitian.val,hn.form_J,hs.dot,ite_eq_right ho,neg_one_mul,Complex.neg_re,Complex.conj_re]
      rfl
    have hr : Stable C.J ((hn.form 0).rad (ker N)) := by
      rw [hn.rad_eq hj hK,radical,orthogonal_ker hn.skew]
      exact Stable.inter hK (Intertwines.range (show Intertwines C.J C.J N from hn.real))
    have hk' : finrank ℂ ((hn.form 0).rad (ker N)) ≤ k := by
      rw [hn.rad_eq hj hK,dim_radical_ker hn.skew (hn.read_columns he),second_cols]
      exact hp.range
    obtain ⟨F,hf,hF,hd,hfd,hfr⟩ := choose_balanced hj hK hJ hr (m := rows (hn.read l) - k)
      (by omega) (by intro hq; obtain ⟨_,_⟩ := hp.parity hq; omega)
    rw [hn.rad_eq hj hK] at hd
    rw [hn.rad_eq hj hF] at hfr
    refine ⟨F,hf,hF,hd,RegularForm.of_dim ?_,by omega,fun h ↦ (ho h).elim⟩
    rw [hfr,hfd]
    split
    · have hq : quaternionic s := by cases s <;> simp_all [oddFree,orthogonal,quaternionic]
      obtain ⟨_,_⟩ := hp.parity hq
      omega
    · rfl

end RealElement

namespace Parabolic.WittData

variable {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ} {H : ClassicalSpace (U × V × W)}
  (Z : WittData C D H)

include Z

theorem small (hs : RowType C s 0) (hn : RealElement C N) (he : N^l = 0)
    (hp : Permitted s (finrank ℂ U) (hn.read l)) (hz : z ∈ choices s (finrank ℂ U) (hn.read l))
    (hk : ¬ rows (hn.read l) ≤ finrank ℂ U) :
    Realizes C D H N s l (point (term s (finrank ℂ U) (hn.read l) z)) := by
  obtain ⟨F,hf,hF,hd,hreg,hm,hsg⟩ := hn.choose_residual hs he hp hz hk
  have hj : JSquare (quaternionic s) C.J := JSquare.of_classical hs.square
  have hK : Stable C.J (ker N) := by simpa using hn.stable_ker 1
  obtain ⟨A,hA,ha,hi,honto⟩ := hj.prescribed (Z.left_sq hs) hK hF hf hm.le
  have hdis : Disjoint (ker A) (radical C.B (ker N)) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    exact Submodule.disjoint_def.mp hd x hy (by rw [← hi]; exact ⟨hy.1,hx⟩)
  rw [← hi] at hreg hsg
  have hrep : (assemble C D N A (0 : W →ₗ[ℂ] U)).Representative C D (orthogonal s) :=
    ⟨Z.compatible hn.skew (by simp),hs.sign,Z.images hn.skew ha,
      .inr ⟨honto hm,hdis,hreg,rfl⟩⟩
  have h := Z.realize hn hA (by intro w; simp) hrep
  refine ⟨A,0,h,h.read_of_indices hs he hp.positive hz ⟨fun h' ↦ (hk h').elim,?_⟩⟩
  intro _ ho
  exact (hsg ho) ▸ h.residual_lower

end Parabolic.WittData
end BMSZ.Orbit
