import CombUnipotent.Analysis.NativeRallisIdempotent

/-! # A simple action with zero character kills every left finite test -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two Analysis.StarExact
open Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis.CW.Images.Ordinary
open WavefrontRow.Incidence.Germs.Column
open InducedUnitary (operators)
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {R : ClassicalGroup} {A B : Theory.Action R.G}

namespace Hecke
open MatrixFamily

theorem vanishes (a : Admitted R A) (s : A.Simple) (h : trace a = 0)
    (f : tests R) (x : A.V) : (evaluation a f).op x = 0 := by
  let φ : Unit → tests R := fun _ ↦ f
  let q : ∀ _ : Unit, Admitted R A := fun _ ↦ a
  let p := family φ (π := fun _ : Unit ↦ A) q
  let v : image a φ := probe a φ () x
  by_contra hne
  have hv : v ≠ 0 := fun he ↦ hne (congrArg Subtype.val he)
  have hc : Cyclic (generated p) :=
    generated_cyclic p (fun _ ↦ compress_cyclic a φ s)
  obtain ⟨e,he,ht⟩ := trace_witness _ hc
    (generated_mul p (family_mul φ (π := fun _ : Unit ↦ A) q)) () v hv
  apply ht
  clear ht
  induction he using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨⟨j,g⟩,rfl⟩ := hb
    change LinearMap.trace ℂ (image a φ) (compress a φ (j,g)) = 0
    rw [compress_trace,h,LinearMap.zero_apply]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [Pi.add_apply,map_add,hx,hy,add_zero]
  | smul c x _ hx => rw [Pi.smul_apply,map_smul,hx,smul_zero]

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
