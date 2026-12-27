import CombUnipotent.Analysis.IntegralMarkCharacterLaws
import CombUnipotent.Analysis.IntegralCycleAssignment

/-! # Polynomial extension of the compact determinant twists -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

universe u
variable {G K V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart}
  {L M N : Type u}
  [AddCommGroup L] [Module (Poly V) L]
  [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {v : K → L →+ L} {w : K → M →+ M} {t : K → N →+ N}
  {u₀ : G → L →+ L} {u₁ : G → M →+ M} {u₂ : G → N →+ N}
  {ρ : K → G} {I : Ideal (Poly V)}
variable [Module ℂ L] [IsScalarTower ℂ (Poly V) L]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  {d₀ : Compatible s u₀} {d : Compatible s u₁} {d₂ : Compatible s u₂}

open Characters MvPolynomial

theorem grade_polynomial (C : ClassicalSpace V) (a : ℂ) :
    ∃ f : Poly V, ∀ g ∈ C.complexK, ev g.toLinearMap f = gradeDet C g a := by
  let U := C.S.eigenspace a
  let b := Module.finBasis ℂ U
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr U.subtype_injective)
  let coord (i j : Fin (finrank ℂ U)) : Coordinate V :=
    ((b.coord i).comp p).comp (LinearMap.applyₗ (b j).val)
  let M : Matrix _ _ (Poly V) := Matrix.of fun i j ↦ X (coord i j)
  refine ⟨M.det,fun g hg ↦ ?_⟩
  have hs := stable hg a
  rw [RingHom.map_det,gradeDet,hs.det,← LinearMap.det_toMatrix b]
  apply congrArg Matrix.det
  ext i j
  change ev g.toLinearMap (X (coord i j)) = _
  rw [ev,eval_X,LinearMap.toMatrix_apply]
  change b.coord i (p (U.subtype (hs.auto (b j)))) = _
  rw [← LinearMap.comp_apply p U.subtype,hp,LinearMap.id_apply,Basis.coord_apply]
  rfl

theorem character_polynomial (s : PolarOrbit.Cover G C) (p q : ℕ) :
    ∃ f : Poly V, ∀ g, ev (s.rep g).toLinearMap f = character s p q g := by
  obtain ⟨a,ha⟩ := grade_polynomial C 1
  obtain ⟨b,hb⟩ := grade_polynomial C (-1)
  refine ⟨a^p * b^q,fun g ↦ ?_⟩
  rw [map_mul,map_pow,map_pow,ha _ (s.compact g),hb _ (s.compact g)]
  rfl

omit [FiniteDimensional ℂ V] in
theorem multiplied (d : Compatible s u₁) (χ : G →* ℂ) :
    Compatible s (scale χ u₁) where
  one m := by change χ 1 • u₁ 1 m = _; rw [map_one,d.one,one_smul]
  mul g h m := by
    change χ (g*h) • u₁ (g*h) m = χ g • u₁ g (χ h • u₁ h m)
    rw [map_mul,d.mul,d.linear,mul_smul]
  linear g c m := by
    change χ g • u₁ g (c • m) = c • (χ g • u₁ g m)
    rw [d.linear,smul_comm]
  semi g p m := by
    change χ g • u₁ g (p • m) = _ • (χ g • u₁ g m)
    rw [d.semi,← IsScalarTower.algebraMap_smul (Poly V) (χ g),smul_comm,
      IsScalarTower.algebraMap_smul]

theorem algebraic (ha : d.Algebraic) (p q : ℕ) :
    (multiplied d (character s p q)).Algebraic := by
  intro m
  obtain ⟨f,hf⟩ := character_polynomial s p q
  obtain ⟨F,hF,he⟩ := ha m
  have hs : Regular.Scalar (fun z ↦ eval z f) := ⟨f,fun _ ↦ rfl⟩
  refine ⟨_,Regular.Expression.smul hs hF,?_⟩
  intro g
  change ev (s.rep g).toLinearMap f • F _ = s.vacuum g • (character s p q g • u₁ g m)
  rw [hf,he,Compatible.twist_apply,smul_comm]

end BMSZ.Analysis.SectionTen.Moment.Cycle
