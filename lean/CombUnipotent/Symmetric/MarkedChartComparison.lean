import CombUnipotent.Symmetric.MarkedChartGrids

/-! # Character comparison with all lattice labels and the central test -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module FiniteIrrep

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G H : Type} [Group G] [Group H] [IsMulCommutative H]
  {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (B : Basis (Fin n) ℂ V) {x : Marked n} {u : Bool}

theorem class_chart_iff (e : x.motions u → G) (f : H ≃* G) (a : S n)
    (T : (Fin n → ℤ) → G →* ℂ) (d : (Fin n → ℤ) → Dual ℂ (diagonalLie B))
    (z : G) (c : ℂ) (L : (Fin n → ℤ) → H →* ℂ)
    (P : (Fin n → ℤ) → (H →* ℂ) → Prop) (k : H)
    (ht : ∀ β, (T β).comp f.toMonoidHom = L (arrange a β))
    (hd : ∀ ν χ, HasCartanDifferential B e χ (d ν) ↔
      P (arrange a ν) (χ.comp f.toMonoidHom))
    (hz : f k = z) (Γ : (Fin n → ℤ) → IrrepClasses G) :
    ClassFamily B e T d z c Γ ↔
      let γ := Equiv.arrowCongr (arrange a).toEquiv (FiniteIrrep.coordinates f) Γ
      (∀ μ b, γ (μ + b) = γ μ * L b) ∧
      (∀ μ, P μ (γ μ)) ∧ ∀ μ, γ μ k = c := by
  let χ := fun ν ↦ FiniteIrrep.coordinates f (Γ ν)
  unfold ClassFamily
  exact and_congr
    ((forall_congr' fun ν ↦ forall_congr' fun β ↦
      tensor_in_chart f (Γ ν) (Γ (ν + β)) (T β) _ (ht β)).trans
        (arrange_tensor_iff a χ L))
    (and_congr
      ((forall_congr' fun ν ↦
        differential_in_chart f B e (d ν) (Γ ν) (P (arrange a ν)) (hd ν)).trans
          (arrange_test_iff a χ P))
      ((forall_congr' fun ν ↦ value_in_chart f (Γ ν) z k hz c).trans
        (arrange_scalar_iff a χ k c)))

variable (a : S n) (w : Fin n → ℤ)
  (T : (Fin n → ℤ) → G →* ℂ) (d : (Fin n → ℤ) → Dual ℂ (diagonalLie B))

def ordinaryClassEquiv (f : x.torus u ≃* G)
    (ht : ∀ β, (T β).comp f.toMonoidHom = x.latticeChar u (arrange a β))
    (hd : ∀ ν χ, HasCartanDifferential B (fun v : x.motions u ↦ f (ray v)) χ (d ν) ↔
      HasWeight (χ.comp f.toMonoidHom) (translateWeight w (arrange a ν))) :
    {Γ // ClassFamily B (fun v : x.motions u ↦ f (ray v)) T d 1 1 Γ} ≃ x.Ordinary u w := by
  refine (Equiv.subtypeEquiv
    (Equiv.arrowCongr (arrange a).toEquiv (FiniteIrrep.coordinates f))
      ?_).trans (ordinaryGridEquiv x u w)
  intro Γ
  exact (class_chart_iff B _ f a T d 1 1 (x.latticeChar u)
    (fun μ χ ↦ HasWeight χ (translateWeight w μ)) 1 ht hd (map_one f) Γ).trans
    (and_congr Iff.rfl (and_iff_left (fun _ ↦ map_one _)))

def coverClassEquivOfChart (f : x.detCover ≃* G) (z : G)
    (ht : ∀ β, (T β).comp f.toMonoidHom =
      (x.latticeChar true (arrange a β)).comp (Det.project x))
    (hd : ∀ ν χ, HasCartanDifferential B (fun v : x.motions true ↦ f (Det.up v)) χ (d ν) ↔
      Det.HasLiftWeight (χ.comp f.toMonoidHom) (translateWeight w (arrange a ν)))
    (hz : f (Det.deck x) = z) :
    {Γ // ClassFamily B (fun v : x.motions true ↦ f (Det.up v)) T d z (-1) Γ} ≃
      x.Genuine w :=
  (Equiv.subtypeEquiv (Equiv.arrowCongr (arrange a).toEquiv (FiniteIrrep.coordinates f))
    (class_chart_iff B _ f a T d z (-1)
      (fun b ↦ (x.latticeChar true b).comp (Det.project x))
      (fun μ χ ↦ Det.HasLiftWeight χ (translateWeight w μ)) (Det.deck x) ht hd hz)).trans
        (coverGridEquiv x w)

end BMSZ.Counting.Symmetric.Marked.Cartan
