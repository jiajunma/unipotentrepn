import CombUnipotent.Analysis.OpenCellCompactControl

/-! # From ordinary compact section tests to uniform Hilbert-valued tests -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure
variable {K E U Q : Type*} [Group K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {σ : K →* (E →L[ℂ] E)} {P : Set (ℝ → K)}
  {ev : E →L[ℂ] U} {A B : U →L[ℂ] U}

variable [TopologicalSpace K] [CompactSpace K] {τ : ℂ →+* ℂ} [RingHomIsometric τ]
  {j : U →SL[τ] Q} {J₀ : E →SL[τ] C(K,Q)}
  {L : Type*} {S : L → U →L[ℂ] U} {Y : Set (ℝ → L)}

/-- Topological control by uniform right derivatives in arbitrary
continuous seminorms on the fibre. -/
structure Jets (ev : E →L[ℂ] U) (σ : K →* (E →L[ℂ] E)) (P : Set (ℝ → K)) : Prop where
  out : ∀ p : Seminorm ℂ E, Continuous p →
    ∃ (q : Seminorm ℂ U) (n : ℕ) (T : Fin n → E →L[ℂ] E) (C : ℝ),
      Continuous q ∧ 0 ≤ C ∧ (∀ i, Word σ P (T i)) ∧
      ∀ u r, 0 ≤ r → (∀ i k, q (ev (σ k (T i u))) ≤ r) → p u ≤ C*r

omit [IsUniformAddGroup U] in
theorem Jets.uniform
    (t : Jets ev σ P) (hU : SmoothTopology S Y ((normSeminorm ℂ Q).comp j.toLinearMap))
    (h : ∀ A, Word S Y A → Transfer ev σ P A)
    (he : ∀ u k, J₀ u k = j (ev (σ k u))) : SmoothTopology σ P (uniformNorm J₀) := by
  constructor
  intro p hp
  obtain ⟨q,n,T,C,hq,hc,ht,hp'⟩ := t.out p hp
  obtain ⟨m,R,D,hd,hr,hq'⟩ := hU.out q hq
  obtain ⟨l,Z,B,hb,hz,hs⟩ := joint_bound (σ := σ) (P := P) (q := uniformNorm J₀)
    (fun i u k ↦ ‖j (R i (ev (σ k u)))‖) (fun i ↦ (h _ (hr i)).bound he)
  let e : Fin n × Fin l ≃ Fin (n*l) := finProdFinEquiv
  refine ⟨n*l,fun i ↦ (Z (e.symm i).2).comp (T (e.symm i).1),C*(D*B),by positivity,
    fun i ↦ (hz _).comp (ht _),fun u r hu h₀ ↦ ?_⟩
  rw [mul_assoc,mul_assoc]
  apply hp' u _ (by positivity)
  intro i k
  apply hq' _ _ (by positivity)
  intro y
  apply hs (T i u) r hu _ y k
  intro z
  simpa only [e.symm_apply_apply,ContinuousLinearMap.comp_apply] using! h₀ (e (i,z))

omit [TopologicalSpace K] [CompactSpace K] in
theorem jets_of_generators {I : Type*} {q : I → Seminorm ℂ U}
    {T : I → E →L[ℂ] E} {s : I → Seminorm ℂ E}
    (hq : ∀ i, Continuous (q i))
    (ht : ∀ i, Word σ P (T i)) (hs : WithSeminorms s)
    (hb : ∀ i u r, 0 ≤ r → (∀ k, q i (ev (σ k (T i u))) ≤ r) → s i u ≤ r) :
    Jets ev σ P := by
  constructor
  intro p hp
  obtain ⟨S,c,_,hc⟩ := Seminorm.bound_of_continuous hs p hp
  let e := S.equivFin
  refine ⟨S.sup q,S.card,fun i ↦ T (e.symm i).val,c,
    Seminorm.continuous_finsetSup (fun i _ ↦ hq i),c.val_nonneg,fun _ ↦ ht _,
    fun u r hr h ↦ (hc u).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ c.val_nonneg
  apply Seminorm.finset_sup_apply_le hr
  intro i hi
  apply hb _ _ _ hr
  intro k
  apply ((Finset.le_sup (f := q) hi) _).trans
  simpa only [e.symm_apply_apply] using h (e ⟨i,hi⟩) k

end Compact
end BMSZ.Analysis.OpenCell
