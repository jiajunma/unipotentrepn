import CombUnipotent.AC.LiftMap

/-! # Vanishing on the opposite central character -/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {i : (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))).points}
  {j : (orbitRanks P xs).points}

variable (hs : ClassicalCover s) (ht : ClassicalCover t) (c : Polarized P Q xs α β)

variable (A : Generator s (DualPart.momentDescent xs (finrank ℂ V)))
  (g : At s A.base) (hg : s.rep g.val = 1)
  (ho : ∀ x, s.vacuum g.val • A.action g x = -x)

include hg ho

omit [FiniteDimensional ℂ W] in
theorem opposite_space (f : W →ₗ[ℂ] V) : Subsingleton (Space A.action f) := by
  have hm : g.val ∈ s.stabilizer f := by intro v; rw [hg]; rfl
  have he (x : Space A.action f) : x = 0 := by
    obtain ⟨x,rfl⟩ := (relations A f).mkQ_surjective x
    have h : (relations A f).mkQ (s.vacuum g.val • A.action g x) =
        (relations A f).mkQ x := (Submodule.Quotient.eq _).mpr (diff _ A.action g hm x)
    rw [ho,map_neg] at h
    have hz : (2 : ℂ) • (relations A f).mkQ x = 0 := by
      rw [two_smul]
      exact (congrArg (· + (relations A f).mkQ x) h.symm).trans (neg_add_cancel _)
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  exact ⟨fun x y ↦ (he x).trans (he y).symm⟩

include hs ht c in
theorem opposite_zero
    {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}
    (hL : OnGenerators L) :
    L ((Stabilizer.full s (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V)))).bundle A) =
      0 := by
  rw [on_bundle hs ht c hL,total]
  apply Finset.sum_eq_zero
  intro j _
  unfold piece
  split
  next h =>
    have := opposite_space A g hg ho h.choose
    exact Stabilizer.ofAction_zero _
  exact rfl

end BMSZ.AC.Joint
