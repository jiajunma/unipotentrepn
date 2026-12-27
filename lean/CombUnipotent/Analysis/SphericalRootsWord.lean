import CombUnipotent.Analysis.SphericalRootsHaar

/-! # Ordered products in root coordinates and the chain measure -/

noncomputable section
namespace BMSZ.Analysis.Positive.Bruhat.Word
open MeasureTheory MeasureTheory.Measure

def cut (n m : ℕ) : Coord (n+m) ≃ᵐ Coord n × Coord m :=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv)).symm

theorem cut_volume (n m : ℕ) : MeasurePreserving (cut n m) := by
  unfold cut
  apply MeasurePreserving.symm
  exact (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ ↦ ℝ))

def partition (n m k : ℕ) : Coord (n+(m+k)) ≃ᵐ Coord n × Shell.Space m k :=
  (cut n (m+k)).trans ((MeasurableEquiv.refl _).prodCongr (cut m k))

theorem partition_volume (n m k : ℕ) : MeasurePreserving (partition n m k) :=
  ((MeasurePreserving.id _).prod (cut_volume m k)).comp (cut_volume n (m+k))

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B] {D : ANCoordinates B K}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {S : Seed D E}

def dim : List (Root S) → ℕ
  | [] => 0
  | P :: ps => dim ps + (P.m + P.n)

def eval : (ps : List (Root S)) → Coord (dim ps) → G
  | [], _ => 1
  | P :: ps, x =>
    let y := partition (dim ps) P.m P.n x
    P.factor y.2 * eval ps y.1

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

theorem eval_meas (ps : List (Root S)) : Measurable (eval ps) := by
  induction ps with
  | nil => exact measurable_const
  | cons P ps ih =>
    have h := (partition_volume (dim ps) P.m P.n).measurable
    exact (P.factor_cont.measurable.comp h.snd).mul (ih.comp h.fst)

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem permute (n m k : ℕ) :
    MeasurePreserving (fun p : X × Coord (n+(m+k)) ↦
      ((p.1,(partition n m k p.2).1),(partition n m k p.2).2))
      (μ.prod volume) ((μ.prod volume).prod volume) :=
  ((measurePreserving_prodAssoc μ volume volume).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id μ).prod (partition_volume n m k))

theorem chain_eq (u : X → G) (hu : Measurable u) (ps : List (Root S)) :
    chain (μ.map u) ps = (μ.prod volume).map
      (fun p : X × Coord (dim ps) ↦ eval ps p.2 * u p.1) := by
  induction ps with
  | nil =>
    have hv : (volume : Measure (Coord 0)) Set.univ = 1 := by
      change (Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ))) Set.univ = _
      simp only [Measure.pi_univ,Fintype.prod_empty]
    change μ.map u = (μ.prod volume).map (fun p : X × Coord 0 ↦ (1:G) * u p.1)
    simp only [one_mul]
    rw [show (fun p : X × Coord 0 ↦ u p.1) = u ∘ Prod.fst from rfl,
      ← Measure.map_map hu measurable_fst,Measure.map_fst_prod,hv,one_smul]
  | cons P ps ih =>
    let f := fun p : X × Coord (dim ps) ↦ eval ps p.2 * u p.1
    have hf : Measurable f := ((eval_meas ps).comp measurable_snd).mul (hu.comp measurable_fst)
    let g := fun p : G × Shell.Space P.m P.n ↦ P.factor p.2 * p.1
    have hg : Measurable g := (P.factor_cont.measurable.comp measurable_snd).mul measurable_fst
    have he := Measure.map_prod_map (μ.prod volume) volume hf
      (measurable_id (α := Shell.Space P.m P.n))
    rw [Measure.map_id] at he
    rw [chain,ih,he,Measure.map_map hg (hf.prodMap measurable_id)]
    have hp := permute μ (dim ps) P.m P.n
    rw [← hp.map_eq,Measure.map_map (hg.comp (hf.prodMap measurable_id)) hp.measurable]
    apply congrArg (fun v ↦ Measure.map v _)
    ext1 x
    simp only [Function.comp_apply,Prod.map_apply,g,f,id,eval,mul_assoc]

end BMSZ.Analysis.Positive.Bruhat.Word
