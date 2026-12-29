import CombUnipotent.Howe.FiniteUnique
import CombUnipotent.AC.TargetSymbols
import CombUnipotent.AC.HCPull

/-!
# A good filtration in the actual finite coordinates

Every analytic level consists of compact-finite vectors. Restriction
against the given embedding thus induces an isomorphism on associated
graded modules, preserving each compact operator on the real lifts.
-/

noncomputable section
namespace BMSZ.AC.RealizesFinite
open Module Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment Cycle.Stabilizer.SquareRoot PolynomialImage

variable {S : ClassicalGroup} {E X : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup X] [Module ℂ X]
  {π : S.G →* (E →L[ℂ] E)} {n : ℤ} {d : S.CoverData}
  {M : HC (cover S.space S.sig.kind n) X} {j : X →ₗ[ℂ] E}
  {F : Layers S.V E} (hj : RealizesFinite d π M j)
  (f : Layers.Good (S.native.paths d.finite) S.native.K.subtype (⇑π) F)

include hj f

theorem level_range (i : ℕ) : F.space i ≤ LinearMap.range j := by
  rw [hj.image]
  exact fun x hx ↦ (f.exhausts x).mpr ⟨i,hx⟩

theorem finite_filtration [SeparatingDual ℂ E]
    (hs : ClassicalCover (cover S.space S.sig.kind n)) :
    ∃ (U : HC.Filtration M) (m : Layers.Maps U.levels F j),
      (∀ i, U.levels.space i = (F.space i).comap j) ∧ Function.Bijective m.induced ∧
      ∀ (k : S.native.K) x,
        m.induced (U.good.graded (ClassicalLift.compactLift d.standard.line k) x) =
          f.compact k (m.induced x) := by
  let a := fun u ↦ M.D (HC.direction S.space u)
  have ha (u x) : j (a u x) = F.act u (j x) := by
    obtain ⟨D,he⟩ := f.differential
    rw [← he]
    exact hj.direction D u x
  let A := HC.inverse F j a hj.injective ha
  let m : Layers.Maps A F j := HC.inverse_maps F j a hj.injective ha
  have ho : Function.Surjective m.induced := by
    apply m.onto
    intro i y hy
    obtain ⟨x,rfl⟩ := hj.level_range f i hy
    exact ⟨x,hy,rfl⟩
  have hb : Function.Bijective m.induced := ⟨HC.inverse_injective F j a hj.injective ha,ho⟩
  have hf (i : ℕ) : FiniteDimensional ℂ (A.space i) := by
    have := f.finite i
    exact HC.inverse_degree F j a hj.injective ha i
  have hA : Good A M.K := by
    refine ⟨hf,?_,?_,?_⟩
    · intro x
      have hx : j x ∈ FinitePart S π := by rw [← hj.image]; exact LinearMap.mem_range_self j x
      exact f.exhaustive (j x) hx
    · intro g i y hy
      refine M.reg.stable hs.sheets ?_ g y hy
      intro z x hx
      obtain ⟨k,hk⟩ := lift_onto d n z
      change j (M.K z.val x) ∈ F.space i
      rw [← hk,hj.compact]
      exact f.stable i k _ hx
    have := f.good
    exact (A.finite_iff_recurrence hf).mp (Module.Finite.of_surjective
      (LinearEquiv.ofBijective m.induced hb).symm.toLinearMap
      (LinearEquiv.ofBijective m.induced hb).symm.surjective)
  refine ⟨⟨A,hA,fun _ ↦ rfl⟩,m,fun _ ↦ rfl,hb,?_⟩
  intro k x
  obtain ⟨z,rfl⟩ := A.lower.mkQ_surjective x
  apply congrArg F.lower.mkQ
  exact Subtype.ext (funext fun i ↦ hj.compact k (z.val i))

end BMSZ.AC.RealizesFinite
