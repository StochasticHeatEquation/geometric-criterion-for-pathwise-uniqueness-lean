import Unified.Theory12.BandPath

noncomputable section
open MeasureTheory Filter Topology SheTheorem Set TopologicalSpace
open scoped NNReal ENNReal Matrix
namespace Unified.Theory12

variable {ι : Type*} [Fintype ι] {d x y : ι → ℝ≥0 → ℝ} {a t T : ℝ≥0} {l : ℝ}

theorem dense_between_open {s r z : ℝ≥0} (hs : s < r) {A : Set ℝ≥0} (ho : IsOpen A)
    (hz : z ∈ Icc s r) (ha : z ∈ A) :
    ∃ i, denseSeq ℝ≥0 i ∈ A ∩ Ioo s r := by
  refine (denseRange_denseSeq ℝ≥0).exists_mem_open (ho.inter isOpen_Ioo) ?_
  apply mem_closure_iff.mp _ A ho ha
  rwa [closure_Ioo hs.ne]

/-- A first site reaches the threshold. Strictly before that time all
sites are below it. Within the final positive excursion choose two grid times. -/
theorem first_band (hc : ∀ i, Continuous (d i)) (ha : ∀ i, d i a ≤ 0) (hat : a ≤ t)
    (ht : t ≤ T) {k : ℕ} (hh : ∃ i, width k ≤ d i t) :
    ∃ i r s, crosses (d i) T k r s ∧ a ≤ denseSeq ℝ≥0 r ∧ denseSeq ℝ≥0 s ≤ t ∧
      width k / 2 < d i (denseSeq ℝ≥0 s) - d i (denseSeq ℝ≥0 r) ∧
      ∀ u ∈ Icc (denseSeq ℝ≥0 r) (denseSeq ℝ≥0 s),
        0 ≤ d i u ∧ ∀ j, d j u ≤ width k := by
  let A := ⋃ i, {u | width k ≤ d i u}
  have hA : IsClosed A := isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (hc i)
  obtain ⟨b,hb,hfirst⟩ := (isCompact_Icc.inter_right hA).exists_isLeast
    (show (Icc a t ∩ A).Nonempty from ⟨t,⟨hat,le_rfl⟩,mem_iUnion.mpr hh⟩)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hb.2
  change width k ≤ d i b at hi
  have hlow (u) (hu : u ∈ Ico a b) (j) : d j u ≤ width k :=
    le_of_not_ge fun hj => hu.2.not_ge
      (hfirst ⟨⟨hu.1,hu.2.le.trans hb.1.2⟩,mem_iUnion.mpr ⟨j,hj⟩⟩)
  have hcl : IsClosed {u | d i u ≤ 0} := isClosed_le (hc i) continuous_const
  obtain ⟨v,hv,hlast⟩ := (isCompact_Icc.inter_right hcl).exists_isGreatest
    (show (Icc a b ∩ {u | d i u ≤ 0}).Nonempty from ⟨a,⟨le_rfl,hb.1.1⟩,ha i⟩)
  have hp := width_pos k
  have hv0 : d i v ≤ 0 := hv.2
  have hvb : v < b := lt_of_le_of_ne hv.1.2 (fun e => by rw [e] at hv0; linarith)
  have hpos (u) (hu : u ∈ Ioc v b) : 0 ≤ d i u :=
    le_of_not_ge fun hh' => hu.1.not_ge (hlast ⟨⟨hv.1.1.trans hu.1.le,hu.2⟩,hh'⟩)
  obtain ⟨r,hr,hr'⟩ := dense_between_open hvb
    (show IsOpen {u | d i u < width k/4} from isOpen_lt (hc i) continuous_const)
    (left_mem_Icc.mpr hvb.le) (show d i v < width k/4 by linarith)
  obtain ⟨s,hs,hs'⟩ := dense_between_open hr'.2
    (show IsOpen {u | 3 * width k/4 < d i u} from isOpen_lt continuous_const (hc i))
    (right_mem_Icc.mpr hr'.2.le) (show 3 * width k/4 < d i b by linarith)
  have hh' (u) (hu : u ∈ Icc (denseSeq ℝ≥0 r) (denseSeq ℝ≥0 s)) :
      0 ≤ d i u ∧ ∀ j, d j u ≤ width k :=
    ⟨hpos u ⟨hr'.1.trans_le hu.1,hu.2.trans hs'.2.le⟩,
      hlow u ⟨hv.1.1.trans (hr'.1.le.trans hu.1),hu.2.trans_lt hs'.2⟩⟩
  have hst := hs'.2.le.trans hb.1.2
  refine ⟨i,r,s,⟨hs'.1.le,hst.trans ht,fun u hu =>
    ⟨(hh' u (Ioc_subset_Icc_self hu)).1,(hh' u (Ioc_subset_Icc_self hu)).2 i⟩⟩,
      hv.1.1.trans hr'.1.le,hst,?_,hh'⟩
  change d i (denseSeq ℝ≥0 r) < width k / 4 at hr
  change 3 * width k / 4 < d i (denseSeq ℝ≥0 s) at hs
  linarith

end Unified.Theory12
