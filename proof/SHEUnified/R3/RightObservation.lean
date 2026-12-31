import SHEUnified.R3.DiagonalField

open MeasureTheory Set Filter Topology TopologicalSpace Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal
noncomputable section
namespace SHEUnified.R3

/-- The right-hand counterpart of the countable test for the left field.
No path-space sigma algebra is assumed. -/
theorem right_test {x : ℝ≥0 → ℝ} {s : ℝ≥0} {c : ℝ}
    (h : ContinuousWithinAt x (Ici s) s) :
    c < x s ↔ ∃ j n : ℕ, c < denseSeq ℝ j ∧ s < denseSeq ℝ≥0 n ∧
      ∀ k : ℕ, denseSeq ℝ≥0 k < denseSeq ℝ≥0 n →
        s < denseSeq ℝ≥0 k → denseSeq ℝ j < x (denseSeq ℝ≥0 k) := by
  have hd : Dense (range (denseSeq ℝ≥0)) := denseRange_denseSeq _
  have hr : Dense (range (denseSeq ℝ)) := denseRange_denseSeq _
  have ht : Tendsto x (𝓝[>] s) (𝓝 (x s)) := h.mono Ioi_subset_Ici_self
  constructor
  · intro hc
    obtain ⟨_,⟨j,rfl⟩,hj,hj'⟩ := hr.exists_between hc
    obtain ⟨a,ha,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht (Ioi_mem_nhds hj'))
    obtain ⟨_,⟨n,rfl⟩,hsn,hna⟩ := hd.exists_between (show s < a from ha)
    exact ⟨j,n,hj,hsn,fun k hk hsk => hsub ⟨hsk,hk.trans hna⟩⟩
  · rintro ⟨j,n,hj,hn,hk⟩
    by_contra! hc
    obtain ⟨a,ha,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht (Iio_mem_nhds (hc.trans_lt hj)))
    obtain ⟨_,⟨k,rfl⟩,hsk,hm⟩ := hd.exists_between (lt_min (show s < a from ha) hn)
    exact (hk k (hm.trans_le (min_le_right _ _)) hsk).not_ge
      (le_of_lt (hsub ⟨hsk,hm.trans_le (min_le_left _ _)⟩))

variable {Ω : Type} [mo : MeasurableSpace Ω] {x : ℝ≥0 × Ω → ℝ}

theorem right_observation (ha : ∀ t : ℝ≥0, Measurable (fun ω => x (t,ω)))
    (hr : ∀ ω t, ContinuousWithinAt (fun s => x (s,ω)) (Ici t) t) :
    Measurable x := by
  let t := denseSeq ℝ≥0
  let b := denseSeq ℝ
  let B (j n : ℕ) := (Iio (t n) ×ˢ (univ : Set Ω)) ∩
    ⋂ k : ℕ, ⋂ (_ : t k < t n), (Iio (t k) ×ˢ {ω | x (t k,ω) ≤ b j})ᶜ
  have hB (j n) : MeasurableSet (B j n) := by
    refine (measurableSet_Iio.prod MeasurableSet.univ).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_)
    exact (measurableSet_Iio.prod (ha (t k) (show MeasurableSet (Iic (b j)) from
      measurableSet_Iic))).compl
  apply measurable_of_Ioi
  intro c
  let U := ⋃ j : ℕ, ⋃ (_ : c < b j), ⋃ n : ℕ, B j n
  have hU : MeasurableSet U := MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion (hB j)
  convert hU using 1
  ext p
  change c < x (p.1,p.2) ↔ p ∈ U
  rw [right_test (hr p.2 p.1)]
  simp only [U,B,mem_iUnion,mem_inter_iff,mem_iInter,mem_prod,mem_Iio,mem_univ,and_true,
    mem_compl_iff,mem_ofPred_eq,not_and,not_le,b,t]
  exact ⟨fun ⟨j,n,hj,hn,hk⟩ => ⟨j,hj,n,hn,hk⟩,fun ⟨j,hj,n,hn,hk⟩ => ⟨j,n,hj,hn,hk⟩⟩

theorem right_restriction (T : ℝ≥0)
    (ha : ∀ t ≤ T, Measurable (fun ω => x (t,ω)))
    (hr : ∀ ω t, ContinuousWithinAt (fun s => x (s,ω)) (Ici t) t) :
    Measurable (fun p : Iic T × Ω => x (p.1.val,p.2)) := by
  let y (p : ℝ≥0 × Ω) := x (min p.1 T,p.2)
  have hy : Measurable y := by
    apply right_observation (x := y) (fun t => ha _ (min_le_right t T))
    intro ω t
    have hm : ContinuousWithinAt (fun r : ℝ≥0 => min r T) (Ici t) t :=
      (continuous_id.min continuous_const).continuousWithinAt
    exact (hr ω (min t T)).comp (f := fun r : ℝ≥0 => min r T) (x := t) hm
      (fun r hs => min_le_min (show t ≤ r from hs) le_rfl)
  have he : (fun p : Iic T × Ω => x (p.1.val,p.2)) = y ∘ (fun p => (p.1.val,p.2)) := by
    funext p
    exact congrArg (fun r => x (r,p.2)) (min_eq_left p.1.property).symm
  rw [he]
  exact hy.comp ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd)

variable {D : Finset ℤ} {P : Measure Ω} {F : Filtration ℝ≥0 mo} {L : Model D}
    {N : ℤ → Ω → Measure Raw} {f : ℤ → ℝ}

/-- Progressive measurability of the global process follows directly from
the right regularity of the simulations, even on exceptional records. -/
theorem diagonal_progressive (A : LayerFamily L P F N f) (k : ℕ → ℕ)
    (right : ∀ (T : ℝ≥0) n ω t, ∀ i ∈ D,
      ContinuousWithinAt (fun s => A.X T n (s,ω) i) (Ici t) t) :
    Measurable (diagonalPost A k) ∧
      IsProgressive F (fun t ω => diagonalPost A k (t,ω)) := by
  constructor
  · apply readField_measurable (X := fun n : ℕ => A.X n (k n)) id
    intro n i hi
    exact right_observation (x := fun p => A.X n (k n) p i)
      (fun t => ((A.chain n (k n)).adapted t i hi).mono (F.le t) le_rfl)
      (fun ω t => right n (k n) ω t i hi)
  · intro T
    apply readField_measurable (B := Iic T × Ω) (mb := Subtype.instMeasurableSpace.prod (F T))
      (X := fun n : ℕ => A.X n (k n)) (fun p : Iic T × Ω => (p.1.val,p.2))
    intro n i hi
    exact right_restriction (mo := F T) (x := fun p => A.X n (k n) p i) T
      (fun t ht => ((A.chain n (k n)).adapted t i hi).mono (F.mono ht) le_rfl)
      (fun ω t => right n (k n) ω t i hi)

end SHEUnified.R3
