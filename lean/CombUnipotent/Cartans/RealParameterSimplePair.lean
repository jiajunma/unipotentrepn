import CombUnipotent.Cartans.RealParameterSimpleSigns

/-! # Simple integral reflections in the two parity blocks of the packet -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit Symbols Cartans CartanSp Roots
variable {xs : DualPart} {s : Analysis.Kind} {G : Type} [Group G]
  {T : OrbitTable G} {D : G ≃* integralPair xs s} (E : Coordinates T D)

abbrev readIntegral := E.read.comp T.incl

theorem readIntegral_range (w : Cross (AxisB xs s) (AxisG xs s)) :
    w ∈ (readIntegral E).range ↔ w.1 ∈ weyl _ (badType (.classical s)) ∧
        w.2 ∈ weyl _ (goodIntegral (.classical s)) := by
  constructor
  · rintro ⟨g,rfl⟩
    exact (in_range E _).mp ⟨g,rfl⟩
  · intro h
    have hi : blocks w ∈ T.incl.range.map (display E) := by
      rw [integral_image,integral_group]
      exact blocks_mem.mpr h
    obtain ⟨_,⟨g,rfl⟩,he⟩ := hi
    exact ⟨g,blocks_injective he⟩

variable {b c : ℕ} (e : Fin b ≃ AxisB xs s) (f : Fin c ≃ AxisG xs s)

def simple : Set G :=
  {g | (∃ w, Simple e (badType (.classical s)) w ∧ readIntegral E g = (w,1)) ∨
       (∃ w, Simple f (goodIntegral (.classical s)) w ∧ readIntegral E g = (1,w))}

theorem simple_integral : simple E e f ⊆ T.incl ⁻¹' rootSteps E := by
  intro g hg
  change Roots.Integral _ _ (display E (T.incl g))
  rw [display_read]
  change Roots.Integral _ (Sum.elim (Bpart xs s).x (Gpart xs s).x) (blocks (readIntegral E g))
  rcases hg with ⟨w,hw,he⟩|⟨w,hw,he⟩
  · rw [he]
    apply to_left
    rw [uniform _ (B_coset xs s),eq_6_20]
    exact simple_reflection e hw
  · rw [he]
    apply to_right
    rw [uniform _ (G_coset xs s),eq_6_21]
    exact simple_reflection f hw

theorem simple_generate : Subgroup.closure (simple E e f) = ⊤ := by
  let K := (Subgroup.closure (simple E e f)).map (readIntegral E)
  have hl : weyl _ (badType (.classical s)) ≤ K.comap (MonoidHom.inl _ _) := by
    apply contains_simple e
    intro w hw
    obtain ⟨g,hg⟩ := (readIntegral_range E (w,1)).mpr
      ⟨ref_mem (simple_reflection e hw),Subgroup.one_mem _⟩
    exact ⟨g,Subgroup.subset_closure (Or.inl ⟨w,hw,hg⟩),hg⟩
  have hr : weyl _ (goodIntegral (.classical s)) ≤ K.comap (MonoidHom.inr _ _) := by
    apply contains_simple f
    intro w hw
    obtain ⟨g,hg⟩ := (readIntegral_range E (1,w)).mpr
      ⟨Subgroup.one_mem _,ref_mem (simple_reflection f hw)⟩
    exact ⟨g,Subgroup.subset_closure (Or.inr ⟨w,hw,hg⟩),hg⟩
  apply top_unique
  intro g _
  obtain ⟨hb,hc⟩ := (readIntegral_range E _).mp ⟨g,rfl⟩
  have h : readIntegral E g ∈ K := by
    have hp := K.mul_mem (hl hb) (hr hc)
    simpa [MonoidHom.inl,MonoidHom.inr] using hp
  obtain ⟨u,hu,he⟩ := h
  exact T.inj (E.inj he) ▸ hu

end BMSZ.Counting.RealTorus.Coherent.Signed
