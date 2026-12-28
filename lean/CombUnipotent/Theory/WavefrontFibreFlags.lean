import CombUnipotent.Theory.WavefrontFibreAlignment

/-! # The real fibre over a matrix, as a set of actual isotropic subspaces -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}

/-- Fibre of the real induction resolution. A point consists of an inducing
flag, with the conjugated matrix in the prescribed parabolic slice. -/
def flags (hp : Isotropic C P) (N : Module.End ℂ (middle C P)) (T : Module.End ℂ V) :
    Set (Submodule ℂ V) :=
  {Q | ∃ X ∈ hp.realInductionSet N, ∃ g, Conjugate C C X T g ∧ P.map g.toLinearMap = Q}

omit [FiniteDimensional ℂ V] in
theorem map_eq (P : Submodule ℂ V) (a b : V ≃ₗ[ℂ] V) :
    P.map a.toLinearMap = P.map b.toLinearMap ↔ ∀ x, a.symm (b x) ∈ P ↔ x ∈ P := by
  constructor
  · intro h x
    rw [← P.mem_map_equiv,h,P.mem_map_equiv,b.symm_apply_apply]
  intro h
  ext x
  rw [P.mem_map_equiv,P.mem_map_equiv]
  simpa only [b.apply_symm_apply] using h (b.symm x)

variable (hp : Isotropic C P) {g : V ≃ₗ[ℂ] V} (hx : X ∈ hp.realInductionSet N)
    (hg : Conjugate C C X T g)

def flag (hx : X ∈ hp.realInductionSet N) (hg : Conjugate C C X T g)
    (a : realCentralizer C X) : flags hp N T := by
  have ha : Conjugate C C X X a.val := ⟨⟨rfl,rfl,a.property.1.1,a.property.1.2⟩,a.property.2⟩
  exact ⟨_,X,hx,_,ha.trans hg,rfl⟩

theorem flag_eq (a b : realCentralizer C X) :
    flag hp hx hg a = flag hp hx hg b ↔
      a⁻¹ * b ∈ (fixSpace P).subgroupOf (realCentralizer C X) := by
  rw [Subtype.ext_iff]
  change P.map (a.val.trans g).toLinearMap = P.map (b.val.trans g).toLinearMap ↔ _
  rw [map_eq]
  simp only [LinearEquiv.trans_symm,LinearEquiv.trans_apply,g.symm_apply_apply]
  rfl

end BMSZ.Theory.WavefrontRow.Incidence
