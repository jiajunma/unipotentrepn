import CombUnipotent.Orbit.Eigenflag.TransverseGraphLength
import CombUnipotent.Orbit.Eigenflag.CartanBaseChange

/-! # Summing dimensions over the fixed components of a Cartan quotient -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open Module MvPowerSeries
open scoped Pointwise TensorProduct

variable (α : Type) [Finite α] {A B C P N ι : Type}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A C]
    [AddCommGroup P] [Module A P] [Module.Finite A P] [AddCommGroup N]
    [Module A N] [Module C N] [IsScalarTower A C N] [Fintype ι]

local notation "Fₛ" => FractionRing (MvPowerSeries Unit ℂ)

set_option maxHeartbeats 1800000 in
/-- The common section and the two power bounds suffice for the product
calculation. The affine characters come from the given fixed graphs after
passing to the Cartan quotient and restricting the orbit coordinates. -/
theorem cartan_graph_length {v : B →+* (ι → MvPowerSeries (Option α) ℂ)}
    {g : MvPowerSeries (Option α) ℂ →+* B} {m : ℕ}
    {z : B} (I : Ideal B) (hg : common_section v g) (hz : g (X none) = z)
    (hb : power_bound v z m) (hj : I ≤ RingHom.ker v)
    (hk : ∀ x, v x = 0 → z ^ (m + m) * x ∈ I)
    (hf : ((Ideal.Quotient.mk I).comp g).Finite)
    [Algebra A (B ⧸ I)] {s : A} (hs : algebraMap A (B ⧸ I) s = Ideal.Quotient.mk I z)
    [IsLocalization.Away s C] (f : P →ₗ[A] N)
    [IsLocalizedModule (Submonoid.powers s) f]
    (hr : ∀ x : (B ⧸ I) ⊗[A] P, Ideal.Quotient.mk I z • x = 0 → x = 0)
    (J : Ideal (B ⧸ I)) (n : ℕ) (d : ℕ → ℕ)
    (hn : let M := (B ⧸ I) ⊗[A] P
      J ^ n • (⊤ : Submodule (B ⧸ I)
        (M ⧸ (Ideal.Quotient.mk I z • (⊤ : Submodule (B ⧸ I) M)))) = ⊥) :
    let q := (Ideal.Quotient.mk I).comp g
    letI := (q.comp (orbit_section α).toRingHom).toAlgebra
    let M := (B ⧸ I) ⊗[A] P
    let Q := M ⧸ (Ideal.Quotient.mk I z • (⊤ : Submodule (B ⧸ I) M))
    let w := Ideal.Quotient.lift I v (fun _ h ↦ hj h)
    (∀ j < n, Nonempty (Basis (Fin (d j)) (MvPowerSeries α ℂ)
      (orbit_power (MvPowerSeries α ℂ) Q J j ⧸
        (orbit_power (MvPowerSeries α ℂ) Q J (j+1)).comap
            (orbit_power (MvPowerSeries α ℂ) Q J j).subtype))) →
    ∃ ψ : ι → C →+* Fₛ,
      (∀ i a, ψ i (algebraMap A C a) =
        transverse_series α (w (algebraMap A (B ⧸ I) a) i)) ∧
      (∀ ψ' : ι → C →+* Fₛ, (∀ i a, ψ' i (algebraMap A C a) =
        transverse_series α (w (algebraMap A (B ⧸ I) a) i)) → ψ' = ψ) ∧
      ∑ j ∈ Finset.range n, d j = ∑ i, puncture_rank N (ψ i) := by
  let q := (Ideal.Quotient.mk I).comp g
  let _ := q.toAlgebra
  let _ := (q.comp (orbit_section α).toRingHom).toAlgebra
  let _ := (transverse_series α).toAlgebra
  let _ : Module.Finite (MvPowerSeries (Option α) ℂ) (B ⧸ I) := hf
  let w := Ideal.Quotient.lift I v (fun _ h ↦ hj h)
  dsimp only
  intro b
  have hu : algebraMap (MvPowerSeries (Option α) ℂ) Fₛ (X none) ≠ 0 := (transverse_series_values α).1
  obtain ⟨e, he⟩ := cartan_base_change hg hz hb hj hk Fₛ hu
  have hz' : algebraMap (MvPowerSeries (Option α) ℂ) (B ⧸ I) (X none) = Ideal.Quotient.mk I z :=
    congrArg (Ideal.Quotient.mk I) hz
  obtain ⟨ψ, hψ, unique, h⟩ :=
    transverse_graph_length α (C := C) hs hz' (fun _ ↦ rfl) hr J n d hn b f e
  have hw (x : B ⧸ I) (i : ι) :
      e (1 ⊗ₜ[MvPowerSeries (Option α) ℂ] x) i = transverse_series α (w x i) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact he a i
  refine ⟨ψ, fun i a ↦ (hψ i a).trans (hw _ i), ?_, h⟩
  intro ψ' hψ'
  exact unique ψ' fun i a ↦ (hψ' i a).trans (hw _ i).symm

end BMSZ.Orbit.Eigenflag
