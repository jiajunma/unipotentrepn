import CombUnipotent.Analysis.IntegralGoodGeneration

/-! # The converse good filtration criterion for JAMS (8.1)

Take the degree n+1 component modulo the old layer and the images of the degree-one
operators. Every polynomial variable acts by zero on this obstruction. A finite set
of generators for the associated graded has bounded support, so the obstruction
vanishes in high degree. The generators need not be homogeneous.
-/

noncomputable section

namespace BMSZ.Analysis.SectionTen.Moment.Layers

variable {V X : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] (F : Layers V X)

/-- The old layer together with the images of the raising operators. -/
def nextSpace (n : ℕ) : Submodule ℂ X :=
  F.space n ⊔ Submodule.span ℂ
    {y | ∃ (a : Coordinate V) (x : X), x ∈ F.space n ∧ F.act a x = y}

theorem nextSpace_le (n : ℕ) : F.nextSpace n ≤ F.space (n+1) := by
  refine sup_le (F.mono (Nat.le_succ n)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨a,x,hx,rfl⟩
  exact F.step a n x hx

/-- Extract a component modulo the space predicted by the recurrence. -/
def obstruction (n : ℕ) : F.Gr →ₗ[ℂ] X ⧸ F.nextSpace n :=
  let e : F.sections →ₗ[ℂ] X :=
    { toFun := fun z ↦ z.val (n+1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  F.lower.liftQ ((F.nextSpace n).mkQ.comp e) (by
    intro z hz
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (show z.val (n+1) ∈ F.nextSpace n from
        (show F.space n ≤ F.nextSpace n from le_sup_left) (hz n)))

theorem obstruction_mk (n : ℕ) (z : F.sections) :
    F.obstruction n (F.lower.mkQ z) = (F.nextSpace n).mkQ (z.val (n+1)) := rfl

theorem obstruction_X (n : ℕ) (a : Coordinate V) (y : F.Gr) :
    F.obstruction n (MvPolynomial.X (R := ℂ) a • y) = 0 := by
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective y
  rw [X_smul,symbol_mk,obstruction_mk]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨a,z.val n,z.prop.1 n,rfl⟩)

/-- The kernel is stable under the whole polynomial ring. -/
def obstructionKernel (n : ℕ) : Submodule (Poly V) F.Gr where
  carrier := (LinearMap.ker (F.obstruction n) : Set F.Gr)
  zero_mem' := map_zero _
  add_mem' := fun ha hb ↦ (LinearMap.ker _).add_mem ha hb
  smul_mem' := by
    intro p y hy
    change F.obstruction n y = 0 at hy
    change F.obstruction n (p • y) = 0
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [smul_eq,Symbol.scalar]
      change F.obstruction n (c • y) = 0
      rw [map_smul,hy,smul_zero]
    | add p q hp hq => rw [add_smul,map_add,hp,hq,add_zero]
    | mul_X p a _ => rw [mul_comm,mul_smul,obstruction_X]

theorem generated_of_finite (hf : Module.Finite (Poly V) F.Gr) :
    ∃ N, F.Generated N := by
  obtain ⟨s,hs,ht⟩ := Submodule.fg_def.mp
    (show (⊤ : Submodule (Poly V) F.Gr).FG from hf.fg_top)
  choose z hz using F.lower.mkQ_surjective
  choose b hb using fun y : F.Gr ↦ (z y).prop.2
  obtain ⟨N,hN⟩ := (hs.image b).bddAbove
  refine ⟨N,fun n hn ↦ ?_⟩
  have htop : (⊤ : Submodule (Poly V) F.Gr) ≤ F.obstructionKernel n := by
    rw [← ht]
    refine Submodule.span_le.mpr fun y hy ↦ ?_
    change F.obstruction n y = 0
    have hby : b y ≤ N := hN (Set.mem_image_of_mem b hy)
    rw [← hz y,obstruction_mk,hb y _ (by omega),map_zero]
  intro x hx
  have h : F.obstruction n (F.term (n+1) ⟨x,hx⟩) = 0 := htop Submodule.mem_top
  rw [term,LinearMap.comp_apply,obstruction_mk] at h
  change (F.nextSpace n).mkQ (if n+1 = n+1 then x else 0) = 0 at h
  rw [ite_eq_left rfl] at h
  exact (Submodule.Quotient.mk_eq_zero _).mp h

/-- With finite layers, graded finiteness is equivalent to the corrected recurrence
in JAMS (8.1), including the old layer. -/
theorem finite_iff_recurrence (hf : ∀ n, FiniteDimensional ℂ (F.space n)) :
    Module.Finite (Poly V) F.Gr ↔ ∃ N, ∀ n ≥ N, F.space (n+1) = F.nextSpace n := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := F.generated_of_finite h
    exact ⟨N,fun n hn ↦ le_antisymm (hN n hn) (F.nextSpace_le n)⟩
  rintro ⟨N,hN⟩
  exact Generated.finite (F := F) (N := N) (fun n hn ↦ (hN n hn).le) hf

end BMSZ.Analysis.SectionTen.Moment.Layers
