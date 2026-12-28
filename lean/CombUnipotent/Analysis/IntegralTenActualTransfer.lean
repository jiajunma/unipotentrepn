import CombUnipotent.Analysis.IntegralTenActualEstimates

/-! # Canonical identifications of both quotients and transport of the cycles -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical ComplexConjugate
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology
open BMSZ.Analysis.Positive RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial Symplectic.Two ActualMargins Heisenberg.TensorIdentification
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

namespace ClassicalGroup.Diagram
variable {A S U R : ClassicalGroup} {l m n : ℕ} (d : Diagram S A U R l m n)
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]
variable (γ : UnitaryCharacter A.G)
variable (Z : d.Integrals γ π J μ)
omit [IsTopologicalAddGroup V] [PolynormableSpace ℂ E] [FirstCountableTopology E]

theorem act_left (g : U.G) (a : Triple E (Model l) (Model m)) :
    (Symplectic.target d.second).onQuotient Z.I.left g
      (Z.I.left.form.ker.mkQ (Z.I.fromLeft a)) =
      Z.I.left.form.ker.mkQ (Z.I.fromLeft
        (CompletedTensor.map (ContinuousLinearMap.id ℂ _) ((Symplectic.target d.second).act g) a)) := by
  rw [(Symplectic.target d.second).onQuotient_mk]
  congr 1
  exact DFunLike.congr_fun (CompletedTensor.ext
    (((Symplectic.target d.second).onTensor (Z.I.source.Left 1) g).comp Z.I.fromLeft)
    (Z.I.fromLeft.comp (CompletedTensor.map (ContinuousLinearMap.id ℂ _)
      ((Symplectic.target d.second).act g)))
    (fun _ _ ↦ by simp [Target.onTensor,Iterations.fromLeft])) a

end ClassicalGroup.Diagram

namespace ClassicalGroup.Diagram
variable {A S U R : ClassicalGroup} {l m n : ℕ} (d : Diagram S A U R l m n)
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]
variable (γ : UnitaryCharacter A.G)
variable (Z Z' : d.Integrals γ π J μ)

omit [IsTopologicalAddGroup V] in
theorem compare_left :
    ∃ e : Z.I.LeftLift ≃L[ℂ] Z'.I.LeftLift,
      (∀ x, e (Z.I.left.form.ker.mkQ (Z.I.fromLeft x)) =
        Z'.I.left.form.ker.mkQ (Z'.I.fromLeft x)) ∧
      ∀ g x, e ((Symplectic.target d.second).onQuotient Z.I.left g x) =
        (Symplectic.target d.second).onQuotient Z'.I.left g (e x) := by
  have := S.σfinite
  have := A.σfinite
  obtain ⟨L,hL⟩ := pulled_quotient (Z.I.fromLeft_pair Z.Ω) Z.I.dense_left_dual
    Z.I.left.continuous_form Z.I.open_left.1 Z.I.open_left.2
  obtain ⟨R,hR⟩ := pulled_quotient (Z'.I.fromLeft_pair Z.Ω) Z'.I.dense_left_dual
    Z'.I.left.continuous_form Z'.I.open_left.1 Z'.I.open_left.2
  let e := L.symm.trans R
  have h (x) : e (Z.I.left.form.ker.mkQ (Z.I.fromLeft x)) =
        Z'.I.left.form.ker.mkQ (Z'.I.fromLeft x) := by
    rw [← hL]
    exact (congrArg R (L.symm_apply_apply _)).trans (hR x)
  refine ⟨e,h,fun g x ↦ ?_⟩
  obtain ⟨a,rfl⟩ := (Z.I.left.form.ker.mkQ_surjective.comp Z.I.open_left.2) x
  simp only [Function.comp_apply,d.act_left γ Z,d.act_left γ Z',h]

end ClassicalGroup.Diagram

namespace Associated

variable {G X Y : Type} [Group G] {C : Associated.{0} G}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [T2Space Y]
  {π : G →* (X →L[ℂ] X)} {τ : G →* (Y →L[ℂ] Y)} {v : MarkedCycle}

theorem via (h : C.has π v) (e : X ≃L[ℂ] Y) (he : ∀ g x, e (π g x) = τ g (e x)) :
    C.has τ v := by
  obtain ⟨a,b,ha,hb,eq⟩ := C.exact (r := τ) h e.toContinuousLinearMap e.isOpenMap e.surjective he
  have : Subsingleton e.toContinuousLinearMap.ker := by
    refine ⟨fun x y ↦ Subtype.ext (e.injective ?_)⟩
    exact (show e x.val = 0 from x.property).trans (show e y.val = 0 from y.property).symm
  rw [C.zero ha,zero_add] at eq
  exact eq.symm ▸ hb

theorem via_radical {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    {N M : Submodule ℂ W} (he : N = M) {ρ : G → W → W}
    {r : G →* ((W ⧸ N) →L[ℂ] (W ⧸ N))} {t : G →* ((W ⧸ M) →L[ℂ] (W ⧸ M))}
    (hr : ∀ g u, r g (N.mkQ u) = N.mkQ (ρ g u))
    (ht : ∀ g u, t g (M.mkQ u) = M.mkQ (ρ g u)) : C.has r v → C.has t v := by
  subst M
  have h : r = t := by
    ext g z
    obtain ⟨u,rfl⟩ := N.mkQ_surjective z
    rw [hr,ht]
  rw [h]
  exact id

end Associated

namespace ClassicalGroup.Diagram
variable {A S U R : ClassicalGroup} {l m n : ℕ} (d : Diagram S A U R l m n)
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]
variable (γ : UnitaryCharacter A.G)
variable (Z Z' : d.Integrals γ π J μ)
variable {P : MarkedCycle}
omit [IsTopologicalAddGroup V]

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem transfer_first {C : Associated.{0} S.G} :
    C.has ((Symplectic.target d.first).onQuotient (Z.I.source.step 1)) P →
      C.has ((Symplectic.target d.first).onQuotient (Z'.I.source.step 1)) P :=
  Associated.via_radical (congrArg LinearMap.ker ((Z'.I.source.step 1).unique _
    (Z.I.source.step 1).continuous_form (Z.I.source.step 1).formula))
    (ρ := fun g ↦ (Symplectic.target d.first).onTensor E g)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem transfer_second {D : Associated.{0} U.G}
    (h : D.has ((Symplectic.target d.second).onQuotient Z.I.left) P) :
    D.has ((Symplectic.target d.second).onQuotient Z'.I.left) P := by
  have : IsClosed (Z'.I.left.form.ker : Set (CompletedTensor (Z'.I.source.Left 1) (Model m))) :=
    Pairing.closed_kernel Z'.I.left.continuous_form
  obtain ⟨e,_,he⟩ := d.compare_left γ Z Z'
  exact Associated.via h e he

end ClassicalGroup.Diagram

end BMSZ.Analysis.SectionTen.InductionStep
