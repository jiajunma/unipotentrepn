import CombUnipotent.Theory.WavefrontVerticalProduct

/-! # Recovering the diagonal blocks in a fixed Witt splitting -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

/-- Keep the three diagonal blocks of an arbitrary endomorphism. -/
def blockPart (T : Module.End ℂ V) : Module.End ℂ V where
  toFun x := hp.coordinates
    ((hp.coordinates.symm (T (hp.coordinates.symm x).1.val)).1,
     (hp.coordinates.symm (T (hp.coordinates.symm x).2.1.val)).2.1,
     (hp.coordinates.symm (T (hp.coordinates.symm x).2.2.val)).2.2)
  map_add' x y := by
    simp only [map_add,Prod.fst_add,Prod.snd_add,Submodule.coe_add]
    rw [← map_add]
    rfl
  map_smul' a x := by
    simp only [map_smul,Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,RingHom.id_apply]
    rw [← map_smul]
    rfl

def keepBlocks : Module.End ℂ (Module.End ℂ V) where
  toFun := blockPart hp
  map_add' X Y := by
    ext x
    simp only [blockPart,coe_mk,AddHom.coe_mk,LinearMap.add_apply,map_add,Prod.fst_add,Prod.snd_add]
    rw [← map_add]
    rfl
  map_smul' a X := by
    ext x
    simp only [blockPart,coe_mk,AddHom.coe_mk,LinearMap.smul_apply,map_smul,
      Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]
    rw [← map_smul]
    rfl

theorem keep_diagonal (A : Module.End ℂ P) (Y : Module.End ℂ (middle C P)) :
    keepBlocks hp (hp.diagonal A Y) = hp.diagonal A Y := by
  ext x
  obtain ⟨⟨a,b,c⟩,rfl⟩ := hp.coordinates.surjective x
  have h₁ : hp.coordinates (a,0,0) = a := by simp [coordinates_apply]
  have h₂ : hp.coordinates (0,b,0) = b := by simp [coordinates_apply]
  have h₃ : hp.coordinates (0,0,c) = c := by simp [coordinates_apply]
  change blockPart hp _ _ = _
  simp only [blockPart,coe_mk,AddHom.coe_mk,LinearEquiv.symm_apply_apply]
  rw [← h₁,← h₂,← h₃]
  simp only [diagonal_apply,LinearEquiv.symm_apply_apply]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
