import CombUnipotent.Moment.Single

/-! # The algebraic stabilizer and both regular homomorphisms in Lemma 4.3 -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Mode
open ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

variable (m : Mode) (f : V →ₗ[ℂ] W)

def blocks (z : m.stabilizer C D f) := (z.val.1.toLinearMap,z.val.2.toLinearMap)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem intertwiners :
    Set.range (m.blocks C D f) =
    {z | m.equations C z.1 ∧ m.equations D z.2 ∧ z.2 ∘ₗ f = f ∘ₗ z.1} := by
  ext z
  constructor
  · rintro ⟨⟨⟨a,b⟩,ha,hb,h⟩,rfl⟩
    refine ⟨(m.equations_iff C _).mpr ⟨a,ha,rfl⟩,
      (m.equations_iff D _).mpr ⟨b,hb,rfl⟩,LinearMap.ext fun x ↦ ?_⟩
    have he := LinearMap.congr_fun h (a x)
    rw [howeAction_apply,a.symm_apply_apply] at he
    exact he
  · rintro ⟨ha,hb,h⟩
    obtain ⟨a,ha,ea⟩ := (m.equations_iff C _).mp ha
    obtain ⟨b,hb,eb⟩ := (m.equations_iff D _).mp hb
    refine ⟨⟨(a,b),ha,hb,LinearMap.ext fun x ↦ ?_⟩,Prod.ext ea eb⟩
    rw [← ea,← eb] at h
    rw [howeAction_apply]
    simpa using LinearMap.congr_fun h (a.symm x)

theorem affine_stabilizer : AffineGroup (m.blocks C D f) where
  faithful := by
    intro a b e
    exact Subtype.ext (Prod.ext
      (LinearEquiv.ext (fun x ↦ LinearMap.congr_fun (congrArg Prod.fst e) x))
      (LinearEquiv.ext (fun x ↦ LinearMap.congr_fun (congrArg Prod.snd e) x)))
  closed := by
    let : TopologicalSpace (Module.End ℂ V × Module.End ℂ W) := Zariski.topology _
    rw [intertwiners]
    exact (m.closed_equations C Regular.fst).inter
      ((m.closed_equations D Regular.snd).inter
        ((Regular.snd.compose (Regular.const f)).equal ((Regular.const f).compose Regular.fst)))
  mul :=
    ⟨_,Regular.pair
      ((Regular.fst.comp Regular.fst).compose (Regular.fst.comp Regular.snd))
      ((Regular.snd.comp Regular.fst).compose (Regular.snd.comp Regular.snd)),fun _ _ ↦ rfl⟩
  inv :=
    ⟨_,Regular.pair ((Regular.linear (C.bilAdjoint C)).comp Regular.fst)
      ((Regular.linear (D.bilAdjoint D)).comp Regular.snd),fun z ↦
      Prod.ext (m.inverse_linear C z.prop.1) (m.inverse_linear D z.prop.2.1)⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem regular_include :
    AffineHom (matrix (m.right C D f)) (m.blocks C D f) (m.includeRight C D f) :=
  ⟨_,(Regular.const (1 : Module.End ℂ V)).pair (Regular.linear LinearMap.id),fun _ ↦ rfl⟩

omit [FiniteDimensional ℂ W] in
theorem regular_project :
    AffineHom (m.blocks C D f) (matrix (m.central C (C.momentLeft D f))) (m.project C D f) :=
  ⟨_,Regular.fst,fun _ ↦ rfl⟩

end Mode

end BMSZ.Moment
