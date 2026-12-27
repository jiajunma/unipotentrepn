import CombUnipotent.Analysis.SchwartzUnitary

/-! # Tensor implementers and uniqueness from finite-dimensional motion -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

variable {l m n : ℕ} (A : Orth l m n) (T : Implementer n) (S : Implementer l) (U : Implementer m)

open TensorIdentification
open scoped InnerProductSpace

/-- Compatibility on the finite-dimensional Heisenberg groups.
The central coordinate is assigned to the first summand. -/
structure Motion : Prop where
  one : ∀ a, first A (T.sym a) = S.sym (first A a)
  two : ∀ a, last A (T.sym a) = U.sym (last A a)

def act : Model n ≃L[ℂ] Model n :=
  ((identify A).symm.trans (CompletedTensor.congr S.op U.op)).trans (identify A)

theorem act_apply (u : Model l) (v : Model m) :
    act A S U (identify A (pureTensor u v)) =
      identify A (pureTensor (S.op u) (U.op v)) := by
  simp [act]

theorem act_iso (u v : Model n) : pairing (act A S U u) (act A S U v) = pairing u v := by
  let e := identify A
  let R := act A S U
  have hc : Continuous fun x ↦ wave (R (e x)) := wave_cont.comp (R.continuous.comp e.continuous)
  have hd : Continuous fun x ↦ wave (e x) := wave_cont.comp e.continuous
  obtain ⟨x,rfl⟩ := e.surjective u
  obtain ⟨y,rfl⟩ := e.surjective v
  simp only [pairing_wave]
  revert y
  have hb (x : Product l m) := isClosed_eq
    (hc.inner (𝕜 := ℂ) (continuous_const (y := wave (R (e x)))))
    (hd.inner (𝕜 := ℂ) (continuous_const (y := wave (e x))))
  intro y
  refine CompletedTensor.induct (P := fun k ↦
    ⟪wave (R (e k)),wave (R (e x))⟫_ℂ = ⟪wave (e k),wave (e x)⟫_ℂ) y (hb x) ?_ ?_
  · intro f g
    let z := pureTensor f g
    refine CompletedTensor.induct (P := fun t ↦
      ⟪wave (R (e z)),wave (R (e t))⟫_ℂ = ⟪wave (e z),wave (e t)⟫_ℂ)
      x (isClosed_eq (continuous_const.inner hc) (continuous_const.inner hd)) ?_ ?_
    · intro a b
      simp only [← pairing_wave,e,z,R,act_apply,identify_pair,S.iso,U.iso]
    · intro a b ha hb'
      simp only [map_add,inner_add_right,ha,hb']
  · intro a b ha hb'
    simp only [map_add,inner_add_left,ha,hb']

theorem Motion.cov (h : Motion A T S U) (a : Point n) (u : Model n) :
    act A S U (rho a u) = rho (T.sym a) (act A S U u) := by
  obtain ⟨x,rfl⟩ := (identify A).surjective u
  let R := act A S U
  refine CompletedTensor.induct (P := fun z ↦ R (rho a (identify A z)) =
      rho (T.sym a) (R (identify A z))) x
    (isClosed_eq (R.continuous.comp ((rho a).continuous.comp (identify A).continuous))
      ((rho (T.sym a)).continuous.comp (R.continuous.comp (identify A).continuous))) ?_ ?_
  · intro f g
    simp only [R,identify_rho,act_apply,h.one,h.two,S.cov,U.cov]
  · intro y z hy hz
    simp only [map_add,hy,hz]

def Motion.implementer (h : Motion A T S U) : Implementer n :=
  ⟨act A S U,T.sym,act_iso A S U,h.cov A T S U⟩

theorem Motion.scalar (h : Motion A T S U) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ u v, T.op (identify A (pureTensor u v)) =
      ξ • identify A (pureTensor (S.op u) (U.op v)) := by
  obtain ⟨ξ,hξ,he⟩ := T.projective (h.implementer A T S U) (fun _ ↦ rfl)
  refine ⟨ξ,hξ,fun u v ↦ (he _).trans ?_⟩
  rw [← act_apply]
  rfl

end BMSZ.Analysis.Heisenberg.Kernel
