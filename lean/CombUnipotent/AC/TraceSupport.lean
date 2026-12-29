import CombUnipotent.AC.TraceDetection
import CombUnipotent.AC.TopStratum
import CombUnipotent.AC.NilpotentInputs

/-! # Nilpotent symbols from the central quotient estimate -/

noncomputable section
namespace BMSZ.AC.PowerTraces
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit Symbols
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V}

open ClassicalOrbit

variable {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  {s : Cover G Q} {M : HC s X}

theorem translate_nil (g : Q.isometryGroup) {ξ : Dual ℂ (matrixLie Q)}
    (hn : IsNilpotent (matrix Q ξ)) : IsNilpotent (matrix Q (BMSZ.AC.Isometry.dual g ξ)) := by
  have he := dual_trace g (matrix Q ξ)
  rw [recover] at he
  have hq : g.val.symm.conj (matrix Q ξ) ∈ Q.g := Q.conj_mem_g (g⁻¹).prop (skew _)
  rw [he,retract hq]
  exact hn.map g.val.symm.conjRingEquiv

theorem simple_nil (h : CentralCone Q) (hi : M.Irreducible) :
    ∀ ξ ∈ (enveloping (matrixLie Q)).av M.fibre, IsNilpotent (matrix Q ξ) := by
  obtain ⟨⟨e⟩,ht⟩ := BMSZ.AC.Isometry.components s X M hi
  obtain ⟨χ,_,hj⟩ := central (data Q) e.Q e.simple
  rw [(ht e).2.2]
  intro ξ hξ
  obtain ⟨k,η,hη,rfl⟩ := Set.mem_iUnion.mp hξ
  exact translate_nil _ (h χ e.Q.ann hj.1 η hη)

theorem nil_variety (h : CentralCone Q) (hl : M.FiniteLength) :
    ∀ ξ ∈ (enveloping (matrixLie Q)).av M.fibre, IsNilpotent (matrix Q ξ) := by
  let P := fun (T : Type) [AddCommGroup T] [Module ℂ T] (A : HC s T) ↦
    ∀ ξ ∈ (enveloping (matrixLie Q)).av A.fibre, IsNilpotent (matrix Q ξ)
  refine hl.induction P ?_ ?_
  · intro T _ _ A hT
    have he : (1 : algebra Q) ∈ A.fibre.ann :=
      mem.mpr fun _ ↦ Subsingleton.elim (α := T) _ _
    dsimp only [P,PBW.av]
    rw [PBW.variety_unit _ he]
    exact fun _ he ↦ he.elim
  intro T _ _ A U hi ih
  dsimp only [P]
  erw [(HC.canonical U.prop).av_union]
  intro ξ hξ
  exact hξ.elim (ih ξ) (simple_nil h hi ξ)

/-- Neither a single dense primitive orbit nor a comparison in the
reverse direction enters this use of the PBW support inclusion. -/
theorem nilpotent_of_cone (h : CentralCone Q) (s : Cover G Q) : HC.NilpotentSymbols s := by
  intro _ X _ _ M hl F hF ha x hx
  have hn := nil_variety h hl _ (Symbols.support_subset hF ha ⟨x,hx,rfl⟩)
  rwa [retract hx.1.1] at hn

end BMSZ.AC.PowerTraces
