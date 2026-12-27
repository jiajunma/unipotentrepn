import CombUnipotent.Cartans.RealMatrixPacketGeneratorPath

/-! # A generating set for the stabilizer read from the cross group -/

noncomputable section

namespace BMSZ.Counting.Cartans.Line
open Module Representation
open scoped Classical ComplexConjugate Real

variable {W : Type} [Group W] (L : Line W)

/-- The element relating a translated representative to the chosen one. -/
def factor (g : W) (x : L.Points) : L.K := (L.coset_factor g x).exists.choose

theorem factor_spec (g : W) (x : L.Points) :
    (L.move g x).out * L.incl (L.factor g x) = g * x.out :=
  (L.coset_factor g x).exists.choose_spec

theorem factor_eq {g : W} {x : L.Points} {k : L.K}
    (h : (L.move g x).out * L.incl k = g * x.out) : L.factor g x = k :=
  (L.coset_factor g x).unique (L.factor_spec g x) h

theorem factor_one (x : L.Points) : L.factor 1 x = 1 := by
  apply L.factor_eq
  simp [move]

theorem factor_mul (g h : W) (x : L.Points) :
    L.factor (g*h) x = L.factor g (L.move h x) * L.factor h x := by
  apply L.factor_eq
  have he : L.move (g*h) x = L.move g (L.move h x) := mul_smul _ _ _
  rw [he, map_mul, ← mul_assoc, factor_spec, mul_assoc, factor_spec, mul_assoc]

theorem factor_onto (x : L.Points) (k : L.K) : ∃ g, L.factor g x = k := by
  let g := x.out * L.incl k * x.out⁻¹
  have h : L.Returns x g k := by simp [Returns, g]
  exact ⟨g,L.factor_eq (by rw [(L.fixed x g).mpr ⟨k,h⟩]; exact h)⟩

def schreier (S : Set W) : Set L.K := {k | ∃ g ∈ S, ∃ x, L.factor g x = k}

theorem schreier_generates [Finite W] {S : Set W} (hS : Subgroup.closure S = ⊤) :
    Subgroup.closure (L.schreier S) = ⊤ := by
  have he (w : W) (x : L.Points) : L.factor w x ∈ Subgroup.closure (L.schreier S) := by
    refine OrbitTable.generators_induction hS
      (fun g ↦ ∀ y, L.factor g y ∈ Subgroup.closure (L.schreier S)) ?_ ?_ ?_ w x
    · exact fun g hg y ↦ Subgroup.subset_closure ⟨g,hg,y,rfl⟩
    · simp [factor_one]
    · intro g h hg hh y
      rw [factor_mul]
      exact Subgroup.mul_mem _ (hg _) (hh _)
  apply top_unique
  intro k _
  obtain ⟨w, hw⟩ := L.factor_onto L.origin k
  exact hw ▸ he w L.origin

end BMSZ.Counting.Cartans.Line
