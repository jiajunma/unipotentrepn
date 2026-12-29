import CombUnipotent.Annihilator.PairAction

/-! # Comparing simultaneous and separate filtrations
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}
  {X Y : HCModule S} {U V : Submodule ℂ X.M.V}

namespace HCModule

/-- The layer map for the generated algebra acts on the same subspace.
The induction for the generated operators is applied to the inclusion
and the quotient map separately. -/
def jointFactor (f : Factor X.M Y.M U V)
    (h : ∀ k (v : V), X.action k v ∈ V)
    (e : ∀ k (v : V), f.q ⟨X.action k v, h k v⟩ = Y.action k (f.q v)) :
    Factor X.joint Y.joint U V where
  stable a v := (X.joint_stable V).mpr
    ⟨fun r x hx ↦ f.stable r ⟨x, hx⟩, fun k x hx ↦ h k ⟨x, hx⟩⟩ a v.val v.property
  q := f.q
  surj := f.surj
  kernel := f.kernel
  action a v := by
    let Xop : D.U ⊕ S.K.G → Module.End ℂ X.M.V := Sum.elim X.M.d X.action
    let G : D.U ⊕ S.K.G → Module.End ℂ Y.M.V := Sum.elim Y.M.d Y.action
    have hs : ∀ i, ∀ x ∈ V, Xop i x ∈ V := by
      rintro (r|k) x hx
      · exact f.stable r ⟨x, hx⟩
      · exact h k ⟨x, hx⟩
    let T : D.U ⊕ S.K.G → Module.End ℂ V := fun i ↦ (Xop i).restrict (hs i)
    have hm : ∀ i x, f.q (T i x) = G i (f.q x) := by
      rintro (r|k) x
      · exact f.action r x
      · exact e k x
    have hi := map_lift T Xop V.subtype (fun _ _ ↦ rfl) a v
    have ht : (⟨X.joint.d a v.val, (X.joint_stable V).mpr
        ⟨fun r x hx ↦ f.stable r ⟨x, hx⟩, fun k x hx ↦ h k ⟨x, hx⟩⟩ a v.val v.property⟩ : V)
        = FreeAlgebra.lift ℂ T a v := Subtype.ext hi.symm
    exact (congrArg f.q ht).trans (map_lift T G f.q hm a v)

/-- Restriction to either kind of generator, retaining equivariance on the layer. -/
theorem separateFactor (f : Factor X.joint Y.joint U V) :
    ∃ (g : Factor X.M Y.M U V) (h : ∀ k (v : V), X.action k v ∈ V),
      ∀ k (v : V), g.q ⟨X.action k v, h k v⟩ = Y.action k (g.q v) := by
  obtain ⟨hu, hk⟩ := (X.joint_stable V).mp (fun a x hx ↦ f.stable a ⟨x, hx⟩)
  have he (i : D.U ⊕ S.K.G) (v : V) :
      f.q ⟨Sum.elim X.M.d X.action i v, by
        cases i with
        | inl r => exact hu r v v.property
        | inr k => exact hk k v v.property⟩ = Sum.elim Y.M.d Y.action i (f.q v) := by
    refine Eq.trans (congrArg f.q (Subtype.ext ?_)) ((f.action (FreeAlgebra.ι ℂ i) v).trans ?_)
    · exact congrArg (fun t : Module.End ℂ X.M.V ↦ t v)
        (FreeAlgebra.lift_ι_apply (Sum.elim X.M.d X.action) i).symm
    · exact congrArg (fun t : Module.End ℂ Y.M.V ↦ t (f.q v))
        (FreeAlgebra.lift_ι_apply (Sum.elim Y.M.d Y.action) i)
  exact ⟨⟨fun r v ↦ hu r v v.property, f.q, f.surj, f.kernel, fun r ↦ he (.inl r)⟩,
    fun k v ↦ hk k v v.property, fun k ↦ he (.inr k)⟩

end HCModule

theorem PairSeries.joint_iff {I : Type} {Z : I → HCModule S} {l : List I} :
    PairSeries X Z V l ↔ Series X.joint (fun i ↦ (Z i).joint) V l := by
  constructor
  · intro s
    induction s with
    | nil => exact .nil
    | add _ h f hs he ih => exact .add ih h (HCModule.jointFactor f hs he)
  · intro s
    refine Series.rec (M := X.joint) (A := fun i ↦ (Z i).joint)
      (motive := fun W l _ ↦ PairSeries X Z W l) .nil ?_ s
    intro U W l i _ h f ih
    obtain ⟨g, hs, he⟩ := HCModule.separateFactor (X := X) (Y := Z i) f
    exact .add ih h g hs he

end BMSZ.Counting.Continuation.AV
