import CombUnipotent.Orbit.ParabolicCentralizerDescent

/-! # The orbit comparison before imposing regularity in Proposition A.4(c) -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {N : Module.End ℂ V} {F G P : Submodule ℂ V} {s : Kind}

theorem map_square {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    {A : Submodule ℂ V} {f : V →ₗ[ℂ] Y} {g : Module.End ℂ V}
    {k : V →ₗ[ℂ] Y} {e : Module.End ℂ Y} (h : ∀ x ∈ A, e (f x) = k (g x)) :
    (A.map f).map e = (A.map g).map k := by
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨g x,⟨x,hx,rfl⟩,(h x hx).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨f x,⟨x,hx,rfl⟩,h x hx⟩

namespace Reduction
variable [FiniteDimensional ℂ V] (R : Reduction C N)

/-- No regularity of the restricted forms on F and G is required.
In particular the argument includes the odd alternating case. -/
theorem conjugate_iff (hn : RealElement C N)
    (hf : Hermitian.Stable C.J F) (hl : F ≤ ker N) (hd : Disjoint (radical C.B (ker N)) F)
    (hg : Hermitian.Stable C.J G) (hl' : G ≤ ker N) (hd' : Disjoint (radical C.B (ker N)) G) :
    (∃ g, Conjugate C C N N g ∧ F.map g.toLinearMap = G) ↔
      ∃ e, Preserves R.space R.space e ∧
        (kernelImage C N F).map e.toLinearMap = kernelImage C N G := by
  obtain ⟨u,hu⟩ := R.section_containing hn hf hl hd
  obtain ⟨v,hv⟩ := R.section_containing hn hg hl' hd'
  constructor
  · rintro ⟨g,hg,he⟩
    obtain ⟨e,hr,hh⟩ := u.descend hg
    refine ⟨e,hr,?_⟩
    rw [← u.image hl,← u.image hl']
    exact (map_square (f := u.adjoint) (g := g.toLinearMap) (e := e.toLinearMap)
      (k := u.adjoint) (A := F) (fun x hx ↦ hh x (hl hx))).trans (by rw [he])
  · rintro ⟨e,he,hh⟩
    obtain ⟨g,hg,h⟩ := u.lift_isometry v hn he
    refine ⟨g,hg,?_⟩
    exact (congrArg (Submodule.map g.toLinearMap) (u.recover hu).symm).trans
      ((map_square (f := u.lift) (g := e.toLinearMap) (e := g.toLinearMap)
        (k := v.lift) (fun x _ ↦ h x)).trans (by rw [hh,v.recover hv]))

end Reduction
end BMSZ.Orbit.Parabolic
