import CombUnipotent.Analysis.CartanOrthogonalAdapt

/-! # The four classes of coordinate columns -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

variable [FiniteDimensional ℂ V]


open Tangent
namespace Positive
variable (P : Positive H) {m : ℕ} (e : (Fin m → ℝ) ≃ₗ[ℝ] central H)
  (h : Small C R)

def column (i : Axes R m) : Module.End ℂ V :=
  ((P.basis e h).e (Pi.single i 1)).val

theorem column_eq (i : Axes R m) :
    P.column e h i = Sum.elim (Sum.elim (Sum.elim P.e (fun j ↦ C.theta (P.e j)))
      (fun j ↦ (e (Pi.single j 1)).val)) (fun j ↦ gen H (Pi.single j 1)) i := by
  let w : Space R m := Pi.single i 1
  change P.join (fun j ↦ w (.inl (.inl (.inl j)))) (fun j ↦ w (.inl (.inl (.inr j))))
    (e (fun j ↦ w (.inl (.inr j)))) (fun j ↦ w (.inr j)) = _
  have hz : (fun _ : Fin m ↦ (0:ℝ)) = 0 := rfl
  have hz' : (fun _ : Fin R.rank ↦ (0:ℝ)) = 0 := rfl
  rcases i with (((i|i)|i)|i) <;>
    simp [w,join,sum,Pi.single_apply,hz,hz',ite_smul]
  · funext j; simp [Pi.single_apply]
  · congr 1; funext j; simp [Pi.single_apply]

theorem hs_columns
    (hp : ∀ i j, hs C R (P.e i) (P.e j) = if i = j then 1 else 0)
    (he : ∀ i j, hs C R (e (Pi.single i 1)).val (e (Pi.single j 1)).val =
        if i = j then 1 else 0)
    (i j : Axes R m) :
    hs C R (P.column e h i) (P.column e h j) = if i = j then 1 else 0 := by
  obtain ⟨t,ht⟩ := regular_nonempty R
  have pn (i j : R.Positive) : (fun t ↦ R.rootVal t i) ≠ (fun t ↦ -R.rootVal t j) :=
    fun h ↦ (lt_trans (neg_neg_of_pos (root_pos R ht j)) (root_pos R ht i)).ne
      (congrFun h t).symm
  have pz (i : R.Positive) : (fun t ↦ R.rootVal t i) ≠ 0 :=
    fun h ↦ (root_pos R ht i).ne' (congrFun h t)
  have nz (i : R.Positive) : (fun t ↦ -R.rootVal t i) ≠ 0 :=
    fun h ↦ (neg_neg_of_pos (root_pos R ht i)).ne (congrFun h t)
  rw [column_eq,column_eq]
  rcases i with (((i|i)|i)|i) <;> rcases j with (((j|j)|j)|j) <;> simp only
    [Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,ite_false]
  · exact hp i j
  · exact hs_weight (P.acts i) (P.theta_acts j) (pn i j)
  · exact hs_weight (P.acts i) (central_acts _) (pz i)
  · exact hs_weight (P.acts i) (gen_acts H _) (pz i)
  · exact hs_weight (P.theta_acts i) (P.acts j) (pn j i).symm
  · rw [hs_theta,hp]
  · exact hs_weight (P.theta_acts i) (central_acts _) (nz i)
  · exact hs_weight (P.theta_acts i) (gen_acts H _) (nz i)
  · exact hs_weight (central_acts _) (P.acts j) (pz j).symm
  · exact hs_weight (central_acts _) (P.theta_acts j) (nz j).symm
  · exact he i j
  · exact hs_parity (e _).property.2.1 (gen_theta H _)
  · exact hs_weight (gen_acts H _) (P.acts j) (pz j).symm
  · exact hs_weight (gen_acts H _) (P.theta_acts j) (nz j).symm
  · rw [hs_symm]
    exact hs_parity (e _).property.2.1 (gen_theta H _)
  · exact hs_single H i j

end Positive
end BMSZ.Analysis.Polar.Lie
