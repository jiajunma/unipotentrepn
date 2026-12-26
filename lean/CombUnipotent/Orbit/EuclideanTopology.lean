import CombUnipotent.Orbit.PolynomialRank

/-! # The Euclidean topology on finite dimensional complex spaces -/

noncomputable section

namespace BMSZ.Orbit.Euclidean
open Module Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {A B : Set E}

/-- The topology of the linear coordinates. On finite dimensional spaces
it is the usual topology in any basis. -/
@[instance_reducible] def topology (E : Type*) [AddCommGroup E] [Module ℂ E] : TopologicalSpace E :=
  TopologicalSpace.induced (fun x : E ↦ fun l : Dual ℂ E ↦ l x) inferInstance

theorem coordinates : Continuous[topology E, _] (fun x : E ↦ fun l : Dual ℂ E ↦ l x) :=
  continuous_induced_dom

theorem coordinate (l : Dual ℂ E) : Continuous[topology E, _] (fun x ↦ l x) := by
  let := topology E
  exact (continuous_apply l).comp (coordinates (E := E))

theorem of_coordinates {F : Type*} [TopologicalSpace F] {f : F → E}
    (h : ∀ l : Dual ℂ E, Continuous (fun a ↦ l (f a))) :
    Continuous[_, topology E] f :=
  continuous_induced_rng.mpr (continuous_pi h)

theorem agrees [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    [FiniteDimensional ℂ E] : topology E = (inferInstance : TopologicalSpace E) := by
  apply le_antisymm
  · rw [← continuous_id_iff_le]
    let b := Module.finBasis ℂ E
    let g := fun z : Dual ℂ E → ℂ ↦ ∑ i, z (b.coord i) • b i
    have hg : Continuous g :=
      continuous_finsetSum _ fun i _ ↦ (continuous_apply (b.coord i)).smul continuous_const
    have he : (@id E) = g ∘ (fun x : E ↦ fun l : Dual ℂ E ↦ l x) := by
      ext x
      simp [g,Basis.coord_apply,Basis.sum_repr]
    rw [he]
    exact @Continuous.comp E (Dual ℂ E → ℂ) E (topology E) _ _ _ _ hg (coordinates (E := E))
  · exact continuous_iff_le_induced.mp (continuous_pi fun l : Dual ℂ E ↦
      l.continuous_of_finiteDimensional)

def OpenIn (A B : Set E) : Prop := ∃ U, (topology E).IsOpen U ∧ B = A ∩ U

def DenseIn (A B : Set E) : Prop := B ⊆ A ∧ A ⊆ @closure E (topology E) B

theorem openIn_of_near (hb : B ⊆ A)
    (h : ∀ x ∈ B, ∀ᶠ y in @nhds E (topology E) x, y ∈ A → y ∈ B) : OpenIn A B := by
  let := topology E
  refine ⟨interior {y | y ∈ A → y ∈ B},isOpen_interior,?_⟩
  ext x
  exact ⟨fun hx ↦ ⟨hb hx,mem_interior_iff_mem_nhds.mpr (h x hx)⟩,
    fun hx ↦ interior_subset hx.2 hx.1⟩

theorem polynomial {f : E → ℂ} (hf : f ∈ Zariski.functions E) :
    Continuous[topology E, _] f := by
  let := topology E
  unfold Zariski.functions at hf
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨l,rfl⟩ := h
    exact coordinate l
  | algebraMap r => exact continuous_const
  | add _ _ _ _ ih ig => exact ih.add ig
  | mul _ _ _ _ ih ig => exact ih.mul ig

theorem line (x v : E) : Continuous[_, topology E] (fun t : ℝ ↦ x + (t : ℂ) • v) := by
  apply of_coordinates
  intro l
  simp only [map_add,map_smul,smul_eq_mul]
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

theorem dense_of_lines (hb : B ⊆ A)
    (h : ∀ x ∈ A, ∃ v : E, {t : ℝ | x + (t : ℂ) • v ∉ B}.Finite) : DenseIn A B := by
  let := topology E
  refine ⟨hb,fun x hx ↦ mem_closure_iff.mpr ?_⟩
  intro U hu hx'
  obtain ⟨v,hv⟩ := h x hx
  have hn := (hu.preimage (line x v)).mem_nhds (x := 0) (by simpa)
  by_contra h₀
  exact infinite_of_mem_nhds _ hn (hv.subset fun t ht ht' ↦ h₀ ⟨_,ht,ht'⟩)

theorem DenseIn.meets {D : Set E} (hb : DenseIn A B) (hd : OpenIn A D) (hne : D.Nonempty) :
    (D ∩ B).Nonempty := by
  let := topology E
  obtain ⟨U,hu,rfl⟩ := hd
  obtain ⟨x,hx,hx'⟩ := hne
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp (hb.2 hx) U hu hx'
  exact ⟨y,⟨hb.1 hy',hy⟩,hy'⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem ranks_near {X : Module.End ℂ V} (hx : IsNilpotent X) :
    ∀ᶠ Y in @nhds _ (topology (Module.End ℂ V)) X, ∀ i, powerRank X i ≤ powerRank Y i := by
  let := topology (Module.End ℂ V)
  obtain ⟨f,hf,he,h⟩ := Zariski.certificate (S := X) hx (fun _ ↦ le_rfl)
  exact ((polynomial hf).continuousAt.eventually_ne (by rw [he]; exact one_ne_zero)).mono h

end BMSZ.Orbit.Euclidean
