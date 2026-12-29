import CombUnipotent.Howe.AlgebraicKernel

/-!
# The image of the fixed vector in a simple algebraic target
-/

noncomputable section
namespace BMSZ.AC.Model.AlgebraicJoint
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable {Z : Model s t α β b} {M : HC s X} {N : HC t Y} {R : HC s U} {T : HC t Z'}
  {L : Submodule ℂ (Pol ι)} (C : Z.AlgebraicColumn L)
  (f : Z.AlgebraicJoint M N)

theorem column_range (hl : L ≤ f.val.ker) {r : End ℂ Y}
    (hr : ∀ p y, (C.right p,r y) ∈ Submodule.span ℂ (Set.range fun h ↦ (b.move h p,N.K h y)))
    (hn : N.Irreducible) (hf : f ≠ 0) : (f.val C.v).range = r.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,(f.on_target (C := C) hr C.v x).symm.trans (congrArg (fun p ↦ f.val p x) C.right_fixed)⟩
  let W := ⨅ x, (f.val C.v).range.comap (f.val.flip x)
  have hw (p) : p ∈ W ↔ ∀ x, f.val p x ∈ (f.val C.v).range := Submodule.mem_iInf _
  have hi : Z.BySource W := by
    constructor
    · intro k p hp
      refine (hw _).mpr fun x ↦ ?_
      rw [f.laws.source]
      exact (hw _).mp hp _
    intro A p hp
    refine (hw _).mpr fun x ↦ ?_
    rw [f.laws.sourceLie]
    exact Submodule.neg_mem _ ((hw _).mp hp _)
  have hL : L ≤ W := by
    intro p hp
    refine (hw _).mpr fun x ↦ ?_
    rw [LinearMap.mem_ker.mp (hl hp),LinearMap.zero_apply]
    exact Submodule.zero_mem _
  have hv : C.v ∈ W := (hw _).mpr (LinearMap.mem_range_self _)
  have h := C.bySource W hi hL hv
  rw [← Submodule.map_top,Submodule.map_le_iff_le_comap,← f.spans hn hf]
  apply Submodule.span_le.mpr
  rintro _ ⟨p,x,rfl⟩
  change r (f.val p x) ∈ (f.val C.v).range
  rw [← f.on_target (C := C) hr]
  exact (hw _).mp (h p) x

theorem common_range (g : Z.AlgebraicJoint R N)
    (hl : L ≤ f.val.ker) (hk : L ≤ g.val.ker)
    (hn : N.Irreducible) (hf : f ≠ 0) (hg : g ≠ 0) :
    (f.val C.v).range = (g.val C.v).range := by
  obtain ⟨r,hr⟩ := C.targetTest Y N
  exact (f.column_range C hl hr hn hf).trans (g.column_range C hk hr hn hg).symm

end BMSZ.AC.Model.AlgebraicJoint
