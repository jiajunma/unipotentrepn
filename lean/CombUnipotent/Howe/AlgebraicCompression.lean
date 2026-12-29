import CombUnipotent.Howe.AlgebraicColumns

/-!
# Transporting algebraic compact operations through joint maps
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

variable {Z : Model s t α β b} {M : HC s X} {N : HC t Y}
  (f : Z.AlgebraicJoint M N) {L : Submodule ℂ (Pol ι)} {C : Z.AlgebraicColumn L}

theorem on_source {e : End ℂ X}
    (he : ∀ p x, (C.left p,e x) ∈ Submodule.span ℂ (Set.range fun g ↦ (a g p,M.K g⁻¹ x)))
    (p : Pol ι) (x : X) : f.val (C.left p) x = f.val p (e x) := by
  let A := (f.val.flip x).comp (LinearMap.fst ℂ (Pol ι) X)
  let B := (f.val p).comp (LinearMap.snd ℂ (Pol ι) X)
  have h : Submodule.span ℂ (Set.range fun g ↦ (a g p,M.K g⁻¹ x)) ≤ A.eqLocus B :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun g ↦ f.laws.source g p x)
  exact h (he p x)

theorem on_target {r : End ℂ Y}
    (hr : ∀ p y, (C.right p,r y) ∈ Submodule.span ℂ (Set.range fun h ↦ (b.move h p,N.K h y)))
    (p : Pol ι) (x : X) : f.val (C.right p) x = r (f.val p x) := by
  let A := (f.val.flip x).comp (LinearMap.fst ℂ (Pol ι) Y)
  let B := LinearMap.snd ℂ (Pol ι) Y
  have h : Submodule.span ℂ (Set.range fun g ↦ (b.move g p,N.K g (f.val p x))) ≤ A.eqLocus B :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun g ↦ f.laws.target g p x)
  exact h (hr p (f.val p x))

theorem ker_source : Z.BySource f.val.ker := by
  constructor
  · intro g p hp
    apply LinearMap.ext
    intro x
    rw [f.laws.source,LinearMap.mem_ker.mp hp]
    rfl
  intro A p hp
  apply LinearMap.ext
  intro x
  rw [f.laws.sourceLie,LinearMap.mem_ker.mp hp,LinearMap.zero_apply,neg_zero]
  rfl

theorem ker_target : Z.ByTarget f.val.ker := by
  constructor
  · intro k p hp
    apply LinearMap.ext
    intro x
    rw [f.laws.target,LinearMap.mem_ker.mp hp,LinearMap.zero_apply,map_zero]
  intro B p hp
  apply LinearMap.ext
  intro x
  rw [f.laws.targetLie,LinearMap.mem_ker.mp hp,LinearMap.zero_apply,map_zero]

theorem column (hc : Z.AlgebraicColumns) (hf : f ≠ 0)
    {R : HC s U} {T : HC t Z'} (g : Z.AlgebraicJoint R T) :
    Nonempty (Z.AlgebraicColumn (f.val.ker ⊓ g.val.ker)) := by
  refine hc _ ⟨fun k p h ↦ ⟨f.ker_source.1 k p h.1,g.ker_source.1 k p h.2⟩,
    fun A p h ↦ ⟨f.ker_source.2 A p h.1,g.ker_source.2 A p h.2⟩⟩
    ⟨fun k p h ↦ ⟨f.ker_target.1 k p h.1,g.ker_target.1 k p h.2⟩,
    fun A p h ↦ ⟨f.ker_target.2 A p h.1,g.ker_target.2 A p h.2⟩⟩ ?_
  intro h
  exact hf (Subtype.ext (LinearMap.ker_eq_top.mp (top_unique (h.ge.trans inf_le_left))))

end BMSZ.AC.Model.AlgebraicJoint
