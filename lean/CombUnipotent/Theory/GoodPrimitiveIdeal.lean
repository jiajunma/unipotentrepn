import CombUnipotent.Theory.GoodPrimitiveActions

/-! # Maximality directly from scalar differentiation -/

noncomputable section

namespace BMSZ.Theory.GoodPrimitive
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodOrigin GoodFibre
open Annihilator
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

variable {S : Stage} (d : S.toClassicalGroup.CoverData) (hd : S.sig.dim ≤ 1)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {t : S.G →* (X →L[ℂ] X)} {δ : S.R →ₐ[ℂ] Module.End ℂ X}
  [SeparatingDual ℂ X] [Nontrivial X] (e : InductionStep.Compatible S.dirs t δ)

include d hd e

theorem maximal : IsCoatom (Annihilator.ideal δ) := by
  refine ⟨Annihilator.proper δ,?_⟩
  intro J h
  obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_lt h
  obtain ⟨c,hc⟩ := scalar d hd t e a
  have h₀ : c ≠ 0 := by
    intro he
    apply hn
    exact Annihilator.mem.mpr (fun x ↦ by rw [hc,he,map_zero]; rfl)
  have hx : a - algebraMap ℂ S.R c ∈ Annihilator.ideal δ := by
    exact Annihilator.mem.mpr (fun x ↦ by rw [map_sub,hc,δ.commutes,sub_self]; rfl)
  have hy : algebraMap ℂ S.R c ∈ J := by simpa using J.sub_mem ha (h.le hx)
  apply J.one_mem_iff.mp
  have hz := J.mul_mem_left (algebraMap ℂ S.R c⁻¹) _ hy
  rwa [← map_mul,inv_mul_cancel₀ h₀,map_one] at hz

theorem radical {a : S.R} (h : a * a ∈ Annihilator.ideal δ) : a ∈ Annihilator.ideal δ := by
  obtain ⟨c,hc⟩ := scalar d hd t e a
  have hz : δ (a * a) = 0 := LinearMap.ext (Annihilator.mem.mp h)
  rw [map_mul,hc,← map_mul,← map_zero (algebraMap ℂ (Module.End ℂ X))] at hz
  have hc₀ := mul_self_eq_zero.mp (FaithfulSMul.algebraMap_injective _ _ hz)
  exact Annihilator.mem.mpr (fun x ↦ by rw [hc,hc₀,map_zero]; rfl)

variable {D : LocalData} [LocalAssumptions D] (P : Central.Parameters D S)

theorem annihilator (h : OrbitInput S.rows (root S.sig.kind))
    (c : Infinitesimal δ S.center.incl (S.center.character S.rows)) :
    Annihilator.ideal δ = P.left := by
  have w := pfaffian_zero P h
  have hc := full_of_pfaffian P w c (radical d hd e (pfaffian_squared P w c))
  have u := LocalAssumptions.duflo _ P.registered
  exact (u P.χ).unique ⟨maximal d hd e,(TypeAPacket.over_iff _ _).mpr hc⟩
    (TypeAPacket.maximal_spec u P.χ)

theorem bk (h : OrbitInput S.rows (root S.sig.kind)) (a : S.ideal = P.left)
    (c : Infinitesimal δ S.center.incl (S.center.character S.rows)) :
    algebraicAnn S.native.K.subtype t δ = S.ideal := by
  rw [ann d hd t,annihilator d hd e P h c,a]

end BMSZ.Theory.GoodPrimitive
