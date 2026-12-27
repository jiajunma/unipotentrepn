import CombUnipotent.CountingProof.LegacyBlocks

/-! # Complete output of the historical fill routines -/

namespace BMSZ.Counting.LegacyFill
open Pieri

variable {γ : RootType} {P Q U V : YoungDiagram} {t : Steps}

/-- The literal finite test in the last routine fill_rdot. -/
def fits (P Q : YoungDiagram) : Bool :=
  (List.range (max (P.rowLen 0) (Q.rowLen 0))).all fun i ↦
    let a := P.colLen i
    let b := Q.colLen i
    let c := P.colLen (i+1)
    decide (a ≥ b ∧ a - b ≤ a - c)

theorem fits_iff : fits P Q = true ↔ Vertical Q P := by
  simp only [fits,List.all_eq_true,List.mem_range,decide_eq_true_eq,vertical_iff]
  constructor
  · intro h i
    have hc := P.colLen_anti i (i+1) (Nat.le_succ _)
    by_cases hi : i < max (P.rowLen 0) (Q.rowLen 0)
    · have := h i hi
      omega
    · have hp : P.colLen i = 0 := by
        simpa using TypeA.row_zero (μ := P.transpose) (i := i) (by simp; omega)
      have hq : Q.colLen i = 0 := by
        simpa using TypeA.row_zero (μ := Q.transpose) (i := i) (by simp; omega)
      omega
  · intro h i _
    have := h i
    omega

def afterC (γ : RootType) (Q U V : YoungDiagram) : List Steps :=
  (fillR (rowSource γ Q U V)).map (Steps.mk U V)

def afterD (γ : RootType) (P Q U : YoungDiagram) : List Steps :=
  (fillC (cSource γ P U)).flatMap (afterC γ Q U)

def traces (γ : RootType) (P Q : YoungDiagram) : List Steps :=
  ((fillC (dSource γ P Q)).flatMap (afterD γ P Q)).filter fun t ↦
    fits (lastSource γ t.c t.row) (dots γ Q t.c t.row)

theorem mem_afterC :
    t ∈ afterC γ Q U V ↔ t.d = U ∧ t.c = V ∧ Vertical t.row (rowSource γ Q U V) := by
  cases t
  simp [afterC, eq_comm, and_comm, and_assoc]

theorem mem_afterD :
    t ∈ afterD γ P Q U ↔ t.d = U ∧ Horizontal t.c (cSource γ P U) ∧
      Vertical t.row (rowSource γ Q U t.c) := by
  simp only [afterD,List.mem_flatMap,mem_afterC,mem_fillC]
  constructor
  · rintro ⟨V,h,h₁,rfl,h₂⟩
    exact ⟨h₁,h,h₂⟩
  · rintro ⟨h,h₁,h₂⟩
    exact ⟨_,h₁,h,rfl,h₂⟩

theorem mem_traces : t ∈ traces γ P Q ↔ Admitted γ P Q t := by
  simp only [traces,List.mem_filter,List.mem_flatMap,mem_afterD,mem_fillC,fits_iff]
  constructor
  · rintro ⟨⟨U,h,rfl,h₁,h₂⟩,h₃⟩
    exact ⟨h,h₁,h₂,h₃⟩
  · exact fun h ↦ ⟨⟨_,h.d,rfl,h.c,h.row⟩,h.last⟩

private theorem separate {f : YoungDiagram → List Steps} {l : List YoungDiagram}
    (key : Steps → YoungDiagram) (hl : l.Nodup)
    (hs : ∀ i, (f i).Nodup) (hk : ∀ i t, t ∈ f i → key t = i) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ hs i, hl.imp ?_⟩
  intro i j hij
  apply List.disjoint_left.mpr
  exact fun _ h ht ↦ hij ((hk i _ h).symm.trans (hk j _ ht))

theorem nodup_afterC (γ : RootType) (Q U V : YoungDiagram) : (afterC γ Q U V).Nodup :=
  (nodup_fillR _).map (fun _ _ h ↦ congrArg Steps.row h)

theorem nodup_afterD (γ : RootType) (P Q U : YoungDiagram) : (afterD γ P Q U).Nodup :=
  separate Steps.c (nodup_fillC _) (nodup_afterC γ Q U)
    (fun _ _ h ↦ (mem_afterC.mp h).2.1)

theorem nodup_traces (γ : RootType) (P Q : YoungDiagram) : (traces γ P Q).Nodup :=
  (separate Steps.d (nodup_fillC _) (nodup_afterD γ P Q)
    (fun _ _ h ↦ (mem_afterD.mp h).1)).filter _

def runEquiv (γ : RootType) (P Q : YoungDiagram) :
    {t // t ∈ traces γ P Q} ≃ PBPSet γ P Q :=
  (Equiv.subtypeEquivRight fun _ ↦ mem_traces).trans (paintings γ P Q)

def fill (γ : RootType) (P Q : YoungDiagram) : List PBP :=
  (traces γ P Q).attach.map fun t ↦ (runEquiv γ P Q t).val

theorem mem_fill (τ : PBP) :
    τ ∈ fill γ P Q ↔ τ.γ = γ ∧ τ.P.shape = P ∧ τ.Q.shape = Q := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact (runEquiv γ P Q a).prop
  · intro h
    let e := runEquiv γ P Q
    exact List.mem_map.mpr ⟨e.symm ⟨τ,h⟩,List.mem_attach _ _,
      congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem nodup_fill (γ : RootType) (P Q : YoungDiagram) : (fill γ P Q).Nodup :=
  (nodup_traces γ P Q).attach.map fun _ _ h ↦
    (runEquiv γ P Q).injective (Subtype.ext h)

theorem enumeration (γ : RootType) (P Q : YoungDiagram) :
    (fill γ P Q).Perm (PBP.enumerate γ P Q) :=
  (List.perm_ext_iff_of_nodup (nodup_fill _ _ _) (PBP.nodup_enumerate _ _ _)).mpr
    fun τ ↦ (mem_fill τ).trans (PBP.mem_enumerate _ _ _ τ).symm

theorem length_fill (γ : RootType) (P Q : YoungDiagram) :
    (fill γ P Q).length = Fintype.card (PBPSet γ P Q) :=
  (enumeration γ P Q).length_eq.trans (PBP.length_enumerate γ P Q)

end BMSZ.Counting.LegacyFill
