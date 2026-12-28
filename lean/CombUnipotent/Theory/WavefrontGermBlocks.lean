import CombUnipotent.Theory.WavefrontGermCovariant

/-! # Recovering the two block laws from normalized induction -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)
    (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ)

theorem Covariant.cover {f : U.G → E} (hf : Covariant u π ψ hπ hψ f)
    (l : LeviCover u) (n : u.frame.native.par.N) (y : U.G) :
    f (u.frame.embedding l.1 * l.2.val * n.val * y) =
      smallCharacter u ψ (includeBlock u l.2) • π l.1 (f y) := by
  have h := hf ((embed u).rangeRestrict l) n y
  rw [delta_apply,inducing_apply] at h
  change _ = (Real.sqrt (modulus u l) : ℂ) • (linearCharacter u ψ l.2 • π l.1 (f y)) at h
  rw [smul_smul] at h
  exact h

theorem Covariant.middle {f : U.G → E} (hf : Covariant u π ψ hπ hψ f)
    (g : A.G) (y : U.G) : π g (f (u.frame.embedding g⁻¹ * y)) = f y := by
  have h := Covariant.cover u π ψ hπ hψ hf (g,1) 1 (u.frame.embedding g⁻¹ * y)
  simp [smallCharacter,targetScalar] at h
  rw [map_inv]
  exact h.symm

theorem Covariant.small {f : U.G → E} (hf : Covariant u π ψ hπ hψ f)
    (t : u.frame.native.W.small) (y : U.G) :
    smallCharacter u ψ t • f (t.val⁻¹ * y) = f y := by
  obtain ⟨r,hr,n,hn,e⟩ := (u.frame.native.par.subgroup t.val).mp ⟨t,rfl⟩
  let s : u.frame.native.W.levi := ⟨r,hr⟩
  obtain ⟨w,hw,hw'⟩ := radical_scalar u ψ ⟨n,hn⟩
  have ht : t = includeBlock u s * w := by
    apply Subtype.ext
    change t.val = r * w.val
    exact e.trans (congrArg (r * ·) hw.symm)
  have he : smallCharacter u ψ t = smallCharacter u ψ (includeBlock u s) := by
    change normalizedScalar u ψ t = normalizedScalar u ψ (includeBlock u s)
    rw [ht,map_mul,show normalizedScalar u ψ w = 1 from hw',mul_one]
  have h := Covariant.cover u π ψ hπ hψ hf (1,s) ⟨n,hn⟩ (t.val⁻¹ * y)
  change f (u.frame.embedding 1 * r * n * _) = _ at h
  rw [map_one,one_mul,← e,mul_inv_cancel_left] at h
  rw [he]
  simpa using h.symm

end BMSZ.Theory.WavefrontRow.Incidence.Germs
