import CombUnipotent.AC.HCQuotient

/-! # Both chain conditions on submodules and quotients -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}

theorem FiniteLength.of_strictMono (h : N.FiniteLength) (f : M.Parts → N.Parts)
    (hf : StrictMono f) : M.FiniteLength where
  acc := Subrelation.wf (fun {U V} (e : U > V) ↦ hf e) (InvImage.wf f h.acc)
  dcc := Subrelation.wf (fun {U V} (e : U < V) ↦ hf e) (InvImage.wf f h.dcc)

theorem Respects.of_injective {f : X →ₗ[ℂ] Y} (h : Respects M N f)
    (hi : Function.Injective f) (hn : N.FiniteLength) : M.FiniteLength := by
  apply hn.of_strictMono (fun U ↦ ⟨_,h.map U.prop⟩)
  intro U W hw
  exact (Submodule.map_strictMono_of_injective hi) (show U.val < W.val from hw)

theorem Respects.of_surjective {f : X →ₗ[ℂ] Y} (h : Respects M N f)
    (ho : Function.Surjective f) (hm : M.FiniteLength) : N.FiniteLength := by
  apply hm.of_strictMono (fun U ↦ ⟨_,h.comap U.prop⟩)
  intro U W hw
  exact (Submodule.comap_strictMono_of_surjective ho) (show U.val < W.val from hw)

theorem Sequence.length (e : Sequence M N R) (hn : N.FiniteLength) :
    M.FiniteLength ∧ R.FiniteLength :=
  ⟨e.left.of_injective e.inj hn,e.right.of_surjective e.onto hn⟩

end BMSZ.AC.HC
