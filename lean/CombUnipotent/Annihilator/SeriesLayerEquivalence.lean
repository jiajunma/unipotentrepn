import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesLayerInjective
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.Foundations

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket
variable {Γ : Type} {T : Γ → HCModule S} {k : List Γ} {j : Γ}
    {W W' : Submodule ℂ X.M.V} {ψ : Character D.U}

/-- A full layer over the zero submodule is a pair isomorphism. -/
theorem layer_equivalence
    (q : Wall.Factor X.M Y.M ⊥ ⊤)
    (h : ∀ g (v : (⊤ : Submodule ℂ X.M.V)), X.action g v ∈ (⊤ : Submodule ℂ X.M.V))
    (e : ∀ g (v : (⊤ : Submodule ℂ X.M.V)), q.q ⟨X.action g v, h g v⟩ = Y.action g (q.q v)) :
    HCModule.Equivalent X Y := by
  let a : (⊤ : Submodule ℂ X.M.V) ≃ₗ[ℂ] X.M.V := Submodule.topEquiv
  let b : (⊤ : Submodule ℂ X.M.V) ≃ₗ[ℂ] Y.M.V :=
    LinearEquiv.ofBijective q.q ⟨layer_injective q, q.surj⟩
  have haval (x : X.M.V) : (a.symm x).val = x := by
    simpa [a] using a.apply_symm_apply x
  refine ⟨a.symm.trans b, ?_, ?_⟩
  · intro r v
    change q.q (a.symm (X.M.d r v)) =
      Y.M.d r (q.q (a.symm v))
    have hsub : a.symm (X.M.d r v) =
        (⟨X.M.d r (a.symm v).val, q.stable r (a.symm v)⟩ :
          (⊤ : Submodule ℂ X.M.V)) := by
      apply Subtype.ext
      rw [haval (X.M.d r v), haval v]
    rw [hsub]
    exact q.action r (a.symm v)
  · intro g v
    change q.q (a.symm (X.action g v)) =
      Y.action g (q.q (a.symm v))
    have hsub : a.symm (X.action g v) =
        (⟨X.action g (a.symm v).val, h g (a.symm v)⟩ :
          (⊤ : Submodule ℂ X.M.V)) := by
      apply Subtype.ext
      rw [haval (X.action g v), haval v]
    rw [hsub]
    exact e g (a.symm v)

end BMSZ.Counting.Continuation.AV.Packet
