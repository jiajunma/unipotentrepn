import CombUnipotent.Analysis.ThetaDerived

/-!
# Finite length on the classical covers

We use the defining module of the matrix quotient, the full compact
inverse image, and the lifted differential. No infinitesimal character,
irreducibility or unitarity hypothesis is needed.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open BMSZ.Analysis.SectionTen.Moment QuotientDual HarishChandra StarExact.Decay
open Theory.GoodIntegral.Generation BMSZ.Analysis.Polar.Lie
open scoped Classical Matrix.Norms.Operator
attribute [local instance] dk_compact dk_count dk_right dk_inv dk_finite dk_open

variable {S : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : S.G →* (E →L[ℂ] E)}

/-- On compact finite vectors of a smooth moderate representation,
compact admissibility and the ascending chain condition imply the
descending chain condition for all algebraic Harish-Chandra submodules. -/
theorem SmoothModerate.descending (h : SmoothModerate S π) (d : S.CoverData)
    (D : Differential (S.native.paths d.finite) π) (ha : Admissible S.dk S.native.K.subtype π)
    (acc : WellFounded ((· > ·) : Parts (π := π) S.native.K.subtype D → _ → Prop)) :
    WellFounded ((· < ·) : Parts (π := π) S.native.K.subtype D → _ → Prop) := by
  have := h.poly
  have := h.separated
  have := separating (X := E)
  let w := h.weakAction
  let B := derivative d w
  rw [differential_unique (d := d) D B] at acc ⊢
  obtain ⟨W,hw,hf,hg⟩ := Theta.generating_space d B
    (Theory.GoodIntegral.Generation.relations d w) acc
  obtain ⟨A⟩ := CartanAxes.exists_axes S.space S.sig
  exact dcc_of_tensor B (fun x ↦ (h.strong x).comp continuous_subtypeVal) ha hw
    (fun _ hx ↦ (Theta.mem_generated d B).mp (hg hx)) (Theta.defining S)
    (Theta.compactLine d A) (fun i ↦ (A.a i).val) (fun i ↦ Theta.derived d w (A.a i))
    S.space.S (A.tensor (Theta.derived d w)) (mass_pos S.sig)
    (Theta.line_direction d A) (Theta.compact_words d A)
    (Theta.defining_continuous S) (Theta.defining_velocity d A)
    (Theta.compact_derivative d A w) (fun i ↦ S.space.trace_g (A.a i).prop.1)
    (fun i j ↦ by rw [A.compact_trace]; by_cases hij : i = j <;> simp [hij])
    (Theta.defining_laplace A) (Theta.derived_laplace d A w)
    S.space.S_sq Theta.defining_cartan (Theta.derived_continuous d A w)
    (Theta.derived_tensor d A w) (A.tensor_mirror (Theta.derived d w))
    (Theta.tensor_respects d A w)

/-- The finite length criterion includes the zero representation and rank zero. -/
theorem SmoothModerate.finiteLength (h : SmoothModerate S π) (d : S.CoverData)
    (D : Differential (S.native.paths d.finite) π) (ha : Admissible S.dk S.native.K.subtype π)
    (hs : HarishChandra.Stable (π := π) S.native.K.subtype D (finiteSpace S.native.K.subtype π))
    (acc : WellFounded ((· > ·) : Parts (π := π) S.native.K.subtype D → _ → Prop)) :
    HarishChandra.FiniteLength (π := π) S.native.K.subtype D :=
  ⟨hs,acc,h.descending d D ha acc⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
