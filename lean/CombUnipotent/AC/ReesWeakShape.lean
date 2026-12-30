import CombUnipotent.AC.ReesWeakMixed
import CombUnipotent.AC.ReesWeakEqual

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Orbit
open scoped Classical Fibres

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {R : Type} [Ring R] [Algebra ℂ R]
    {ι : Affine.RingOf Q →ₐ[ℂ] R} {xs : DualPart}
    {G : Type} [Group G] {s : Cover G Q} {u : G →* Rˣ}
    {X : Type} [AddCommGroup X] [Module ℂ X] {N : HC s X}
    {W Y : ModuleCat.{0} R} {z : KGroup s xs} {z' : KGroup (dualCover s) xs}

/-- Both cover conventions, both reductions and all good filtrations
of the specified module have the same weak cycle. -/
theorem weak_on_shape (hw : realizes s ι u xs W z) (hy : realizes s ι u xs Y z)
    (hd : realizes (dualCover s) ι u xs W z')
    (hg : ∀ T : HC.Filtration N, (Mixed.classes s xs).valid T.good.graded ∧
      (Mixed.classes s xs).value T.good.graded = z) :
    weakAgreement ι xs N W Y z z' := by
  refine ⟨Stabilizer.weak s (orbitRanks Q xs) z, rfl, ?_, ?_, ?_, ?_⟩
  · exact weak_eq_of_realizes ι xs hd hw
  · intro c
    exact fibreReads_iff_of_reads ι xs (realizes_reads s ι u xs W hw) c
  · intro c
    exact fibreReads_iff_of_reads ι xs (realizes_reads s ι u xs Y hy) c
  · intro T c
    obtain ⟨hvalid, hvalue⟩ := hg T
    have hread := mixed_reads hvalid
    rw [hvalue] at hread
    exact reads_iff_of_reads (O := orbitRanks Q xs) hread c

end BMSZ.AC.Rees
