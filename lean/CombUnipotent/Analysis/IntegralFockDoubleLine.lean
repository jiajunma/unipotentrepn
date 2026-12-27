import CombUnipotent.Analysis.PositiveAuxiliary
import CombUnipotent.Analysis.IntegralFockDoubleMate

/-! # Identification over the compact subgroup with the square-root model -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic Symplectic.Two ClassicalSpace
  SectionTen.Moment.Fock.Schrodinger

variable {G K : Type*} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel K} {a : Signature}
  (X : Extension G M a) [IsTopologicalGroup G] [LocallyCompactSpace G]

variable {l : ℕ} {A : Canonical.Action G l} (S : A.multiplier.Square)
  (hs : ∀ k : Kernel.compact X.defining.data.rep, S.value k = gradeDet X.defining k)
  (hk : ∀ k ∈ Kernel.compact X.defining.data.rep, (A.lift k).UnitaryFrame)
  (hi : Function.Injective X.cover.proj)

def phaseMap :
    Kernel.compact (X.above S.cover).defining.data.rep →* CompactLine.cover X.defining.space where
  toFun k := ⟨(X.defining.data.rep (S.proj k.val),
    Units.mk0 ((A.multiplier.phase k.val.val):ℂ) (Circle.coe_ne_zero _)),k.property,by
      exact ((S.mem_double k.val.val).mp k.val.property).trans (hs ⟨S.proj k.val,k.property⟩)⟩
  map_one' := by
    apply Subtype.ext
    exact Prod.ext (map_one _) (Units.ext Circle.coe_one)
  map_mul' p q := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_mul X.defining.data.rep _ _
    apply Units.ext
    change (A.multiplier.phase (p.val.val * q.val.val) : ℂ) =
      (A.multiplier.phase p.val.val : ℂ) * (A.multiplier.phase q.val.val : ℂ)
    rw [Multiplier.phase_mul,
      show A.multiplier.value (A.multiplier.base p.val.val) (A.multiplier.base q.val.val) = 1
        from A.trivial_left (hk (S.proj p.val) p.property) _,mul_one,Circle.coe_mul]

include hi in
theorem phase_injective : Function.Injective (X.phaseMap S hs hk) := by
  intro u v h
  apply Subtype.ext
  apply S.ext
  · apply hi
    apply M.rep.injective
    exact congrArg (fun k : CompactLine.cover X.defining.space ↦ k.val.1) h
  apply Circle.ext
  exact congrArg (fun k : CompactLine.cover X.defining.space ↦ k.val.2.val) h

theorem phase_surjective : Function.Surjective (X.phaseMap S hs hk) := by
  rintro ⟨⟨a,z⟩,ha,hz⟩
  obtain ⟨g,rfl⟩ := X.defining_surj a
  have he : z.val ^ 2 = S.value g := hz.trans (hs ⟨g,ha⟩).symm
  have hn : ‖z.val‖ = 1 := by
    have h : ‖z.val‖ ^ 2 = 1 := by rw [← norm_pow,he,S.norm]
    nlinarith [norm_nonneg z.val]
  let u : Circle := ⟨z.val,by change z.val ∈ Metric.sphere (0:ℂ) 1; simpa using hn⟩
  exact ⟨⟨S.lift g u he,ha⟩,Subtype.ext (Prod.ext rfl (Units.ext rfl))⟩

def doubleLine : CompactLine.Metaplectic (X.above S.cover).defining where
  equiv := MulEquiv.ofBijective (X.phaseMap S hs hk)
    ⟨X.phase_injective S hs hk hi,X.phase_surjective S hs hk⟩
  over _ := rfl

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
