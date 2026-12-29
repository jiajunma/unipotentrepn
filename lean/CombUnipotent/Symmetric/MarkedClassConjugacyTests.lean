import CombUnipotent.Symmetric.MarkedClassFamilies
import CombUnipotent.Symmetric.MarkedTriple

/-! # Pullback intertwiners and the graph of subgroup conjugation -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.Frame
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.FiniteIrrep
local notation "characterEquiv" => FiniteIrrep.characterEquiv

theorem conjugate_subgroup_value {G : Type} [Group G] (H K : Subgroup G) (g : G)
    (h : H.map (MulAut.conj g).toMonoidHom = K) (x : H) :
    ((((MulAut.conj g).subgroupMap H).trans (MulEquiv.subgroupCongr h)) x).val = g * x.val * g⁻¹ := by rfl

theorem conjugate_subgroup_graph {G : Type} [Group G] (H K : Subgroup G) (g : G)
    (h : H.map (MulAut.conj g).toMonoidHom = K) (x : H) (y : K) :
    (((MulAut.conj g).subgroupMap H).trans (MulEquiv.subgroupCongr h)) x = y ↔ g * x.val * g⁻¹ = y.val := by
  constructor
  · intro hxy
    exact congrArg Subtype.val hxy
  · intro hxy
    exact Subtype.ext hxy

theorem pull_intertwiner_iff {H K : Type} [Group H] [Group K] [IsMulCommutative H]
    [IsMulCommutative K] (e : H ≃* K) (P : FiniteIrrep H) (Q : FiniteIrrep K) :
    Nonempty (P.act.Equiv (Q.pull e).act) ↔ P.character = Q.character.comp e.toMonoidHom := by rw [← P.class_eq (Q.pull e), P.class_iff (Q.pull e), Q.character_pull e]

theorem pull_class_representatives {H K : Type} [Group H] [Group K] [IsMulCommutative H]
    [IsMulCommutative K] (e : H ≃* K) (p : IrrepClasses H) (q : IrrepClasses K) :
    p.out.character = characterEquiv H p ∧ (q.out.pull e).character = (characterEquiv K q).comp e.toMonoidHom := by
  refine ⟨representative_character p p.out (Quotient.out_eq p), ?_⟩
  rw [q.out.character_pull e, representative_character q q.out (Quotient.out_eq q)]

theorem pull_line_intertwiner {H K : Type} [Group H] [Group K] [IsMulCommutative H]
    [IsMulCommutative K] (e : H ≃* K) (χ : H →* ℂ) (ψ : K →* ℂ) (h : χ = ψ.comp e.toMonoidHom) :
    Nonempty ((FiniteIrrep.line χ).act.Equiv ((FiniteIrrep.line ψ).pull e).act) := by
  refine ⟨(FiniteIrrep.line χ).intertwiner ((FiniteIrrep.line ψ).pull e) ?_⟩
  rw [FiniteIrrep.character_pull, FiniteIrrep.character_line, FiniteIrrep.character_line]
  exact h

theorem conjugate_character_iff {G : Type} [Group G] (H K : Subgroup G) (g : G)
    (h : H.map (MulAut.conj g).toMonoidHom = K) (χ : H →* ℂ) (ψ : K →* ℂ) :
    χ = ψ.comp (((MulAut.conj g).subgroupMap H).trans (MulEquiv.subgroupCongr h)).toMonoidHom ↔ ∀ x : H, ∀ y : K, g * x.val * g⁻¹ = y.val → χ x = ψ y := by
  let e : H ≃* K := ((MulAut.conj g).subgroupMap H).trans (MulEquiv.subgroupCongr h)
  have he_val : ∀ x : H, (e x).val = g * x.val * g⁻¹ := fun x => rfl
  constructor
  · intro hχ x y hxy
    have h1 : χ x = ψ (e x) := DFunLike.congr_fun hχ x
    have h2 : e x = y := Subtype.ext ((he_val x).trans hxy)
    rw [h2] at h1
    exact h1
  · intro hpoint
    apply MonoidHom.ext
    intro x
    exact hpoint x (e x) (he_val x).symm

theorem conjugate_subgroup_permutation {G : Type} [Group G] {W : Type} [AddCommGroup W]
    [Module ℂ W] {n : ℕ} (B D : Basis (Fin n) ℂ W) (ρ : G →* W ≃ₗ[ℂ] W) (hD : Separates D ρ)
    (g : G) (hm : (lineGroup B ρ).map (MulAut.conj g).toMonoidHom = lineGroup D ρ) :
    ∃ σ : S n, Carries B D σ (ρ g) := by exact ((conjugates_iff_map B D ρ g).mpr hm).permutation hD

theorem subgroup_of_permutation {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]
    {n : ℕ} (B D : Basis (Fin n) ℂ W) (ρ : G →* W ≃ₗ[ℂ] W) (g : G) (σ : S n)
    (h : Carries B D σ (ρ g)) :
    (lineGroup B ρ).map (MulAut.conj g).toMonoidHom = lineGroup D ρ := by
  exact (conjugates_iff_map B D ρ g).mp h.conjugates

theorem line_family_inverse {G : Type} [Group G] [IsMulCommutative G] {J : Type}
    (Γ : J → IrrepClasses G) :
    (fun j ↦ (FiniteIrrep.line (characterEquiv G (Γ j))).classOf) = Γ := by
  funext j
  exact (characterEquiv G).symm_apply_apply (Γ j)

end BMSZ.Counting.Symmetric.Marked.Cartan
