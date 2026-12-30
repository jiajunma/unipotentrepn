import CombUnipotent.Analysis.StarGenerationRanks

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen Analysis.SectionTen.Moment
open scoped Classical

variable {V X Y : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {xs : DualPart} {O : OrbitRanks V xs} {w : SYD.Cycle}
    (F : Layers V X) (p : X →ₗ[ℂ] Y) (b : Coordinate V → Module.End ℂ Y)

/-- An injective image with its induced filtration retains every ideal-layer reading. -/
theorem reads_image (hb : ∀ a x, p (F.act a x) = b a (p x))
    (hp : Function.Injective p)
    (hw : O.reads F.Gr w) :
    O.reads (Layers.image F p b hb).Gr w := by
  refine OrbitRanks.reads_transport
    (LinearEquiv.ofBijective (F.maps p b hb).induced ?_) hw
  exact ⟨Layers.injective_image hb hp, F.onto_image p b hb⟩

end BMSZ.AC.Rees
