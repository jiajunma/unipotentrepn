import CombUnipotent.Analysis.OpenCellClosureOperator

/-! # Differential words and their transfer through intertwiners -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
variable {H D A U : Type*} [Group H]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  {π : H → D →L[ℂ] D} {σ : H → A →L[ℂ] A} {ρ : H → U →L[ℂ] U}
  {B : Pairing D A} {C : Pairing D U} {φ : A →L[ℂ] U}


def WeakOn {G : Type*} (S : G → A →L[ℂ] A) (P : Set (ℝ → G)) : Prop :=
  ∀ p ∈ P, Weak (S ∘ p)

/-- Words in directional differentiation of the group action. Only limits
along the single sequence of positive steps are required. -/
inductive Word {G : Type*} (S : G → A →L[ℂ] A) (P : Set (ℝ → G)) : (A →L[ℂ] A) → Prop
  | identity : Word S P (.id ℂ A)
  | derivative {p : ℝ → G} {T : A →L[ℂ] A}
    (hp : p ∈ P)
    (hd : ∀ x, Tendsto (delta (fun t ↦ S (p t) x)) atTop (𝓝 (T x))) : Word S P T
  | comp {T R} (ht : Word S P T) (hr : Word S P R) : Word S P (T.comp R)

variable [PolynormableSpace ℂ U] [FirstCountableTopology U] [CompleteSpace U] [T2Space U]

omit [IsUniformAddGroup A] in
theorem Word.transfer {G : Type*} {S : G → A →L[ℂ] A} {R : G → U →L[ℂ] U}
    {P : Set (ℝ → G)} {T : A →L[ℂ] A} (h : Word S P T)
    (hr : WeakOn R P) (hf : ∀ g x, φ (S g x) = R g (φ x)) :
    ∃ L : U →L[ℂ] U, ∀ x, φ (T x) = L (φ x) := by
  induction h with
  | identity => exact ⟨.id ℂ U,fun _ ↦ rfl⟩
  | @derivative p T hp hd =>
    obtain ⟨L,hL⟩ := (hr p hp).derivative
    refine ⟨L,fun x ↦ tendsto_nhds_unique ?_ (hL (φ x))⟩
    unfold delta
    simpa only [Function.comp_def,delta,map_smul,map_sub,hf]
      using (φ.continuous.tendsto _).comp (hd x)
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨T,hT⟩ := ih₁
    obtain ⟨R,hR⟩ := ih₂
    exact ⟨T.comp R,fun x ↦ by rw [ContinuousLinearMap.comp_apply,hT,hR]; rfl⟩

/-- The seminorms obtained by taking words in a single underlying norm. -/
structure SmoothTopology {G : Type*} (S : G → A →L[ℂ] A) (P : Set (ℝ → G))
    (q : Seminorm ℂ A) : Prop where
  out : ∀ p : Seminorm ℂ A, Continuous p →
    ∃ (n : ℕ) (T : Fin n → A →L[ℂ] A) (c : ℝ), 0 ≤ c ∧ (∀ i, Word S P (T i)) ∧
      ∀ a r, 0 ≤ r → (∀ i, q (T i a) ≤ r) → p a ≤ c * r

omit [IsUniformAddGroup A] in
theorem smoothTopology_of_generators {G I : Type*} {S : G → A →L[ℂ] A} {P : Set (ℝ → G)}
    {T : I → A →L[ℂ] A} {q : Seminorm ℂ A} (hw : ∀ i, Word S P (T i))
    (ht : WithSeminorms (fun i ↦ q.comp (T i).toLinearMap)) :
    SmoothTopology S P q := by
  constructor
  intro p hp
  obtain ⟨s,c,_,hc⟩ := Seminorm.bound_of_continuous ht p hp
  let e := s.equivFin
  refine ⟨s.card,fun i ↦ T (e.symm i).val,c,c.val_nonneg,
    fun _ ↦ hw _,fun a r hr h ↦ (hc a).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ c.val_nonneg
  apply Seminorm.finset_sup_apply_le hr
  intro i hi
  have h₁ := h (e ⟨i,hi⟩)
  simp only [e.symm_apply_apply] at h₁
  exact h₁

end Closure
end BMSZ.Analysis.OpenCell
