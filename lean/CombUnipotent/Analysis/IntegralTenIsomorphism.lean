import CombUnipotent.Analysis.IntegralTenSeries

/-! # The quotient map for a trivial source group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}
namespace Theta
variable (T : Theta S X x)

variable {b : Witness X} (I : T.Integral b)

theorem nonzero_of_trivial [Subsingleton A.G] (hn : Nontrivial X.E) :
    I.matrix.form.ker ≠ ⊤ := by
  obtain ⟨u,hu⟩ := exists_ne (0 : X.E)
  have hv : ∃ v, b.pair u v ≠ 0 := not_forall.mp (fun h ↦ hu (b.paired.left u h))
  obtain ⟨v,hv⟩ := hv
  have : Finite A.G := inferInstance
  have : CompactSpace A.G := inferInstance
  have : IsFiniteMeasure A.dg := inferInstance
  have hμ : 0 < A.dg.real Set.univ := ENNReal.toReal_pos (isOpen_univ.measure_pos A.dg Set.univ_nonempty).ne'
    (measure_ne_top _ _)
  let w := Vacuum.vector T.l
  have h (g : A.G) : coefficients T.input b.pair g u v * T.Ω.coeff (1,g) w w = b.pair u v := by
    rw [Subsingleton.elim g 1]
    change b.pair (T.input 1 u) v * T.Ω.vacuum (1,1) = _
    rw [Symplectic.Two.Fock.vacuum_one,map_one,mul_one]
    rfl
  intro htop
  have hf : I.matrix.form (pureTensor u w) = 0 :=
    LinearMap.mem_ker.mp (by rw [htop]; exact Submodule.mem_top)
  have he : I.matrix.form (pureTensor u w) (pureTensor v w) = 0 := by rw [hf]; rfl
  simp only [I.matrix.formula,h,integral_const] at he
  exact (smul_ne_zero hμ.ne' hv) he

theorem identifies_of_nonzero
    (hi : Positive.Irreducible (fun g ↦ (T.output g).toLinearMap))
    (hp : Projects T.Ω I.matrix T.input) (hk : I.matrix.form.ker ≠ ⊤) : T.Identifies I := by
  have : IsClosed (I.matrix.form.ker : Set (CompletedTensor X.E (Model T.l))) :=
    Pairing.closed_kernel I.matrix.continuous_form
  obtain ⟨f,hf,_,hm,he⟩ := hp
  have hg : ∀ g z, f (T.output g z) = T.quotient b I g (f z) := by
    intro g z
    change f (T.after.val g • Symplectic.full T.Ω T.input g z) =
      T.after.val g • (Symplectic.target T.Ω).onQuotient I.matrix g (f z)
    exact (map_smul f (T.after.val g) (Symplectic.full T.Ω T.input g z)).trans
      (congrArg (T.after.val g • ·) (he g z))
  have hs : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    refine (hi f.ker f.isClosed_ker (kernel_stable hg)).resolve_right ?_
    intro htop
    apply hk
    rw [eq_top_iff]
    intro z _
    rw [← Submodule.Quotient.mk_eq_zero]
    change I.matrix.form.ker.mkQ z = 0
    rw [← hm]
    have mem : (differences T.Ω T.input).mkQ z ∈ f.ker := by rw [htop]; trivial
    exact mem
  let e := LinearEquiv.ofBijective f.toLinearMap ⟨hs,hf.surjective⟩
  have hsymm : Continuous e.symm := by
    rw [hf.continuous_iff]
    change Continuous (e.symm ∘ e)
    simp only [Function.comp_def,e.symm_apply_apply]
    exact continuous_id
  exact ⟨⟨e,f.continuous,hsymm⟩,hm,hg⟩

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
