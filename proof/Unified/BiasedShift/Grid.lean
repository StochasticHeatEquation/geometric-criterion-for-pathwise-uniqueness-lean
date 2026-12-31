import Unified.BiasedShift.FinalTest
import Unified.Local18.TailGrid

noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace SheTheorem ProbabilityTheory
set_option maxHeartbeats 1500000
open scoped NNReal ENNReal Topology
open SHEClosed.Conditional (Scheme)
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot Window05 Original05 HeatStart

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {Q : Measure Ω} {α γ D : ℝ} {r s δ : ℝ≥0}
  {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {c : Scheme α} {d : Driver P F α}

def grid (δ : ℝ≥0) (n : ℕ) := min (denseSeq ℝ≥0 n) δ

def gridFailure (X : Paths.Process Ω) (r s δ : ℝ≥0) (α γ D F : ℝ)
    (R : ℝ≥0 → Ω → ℝ → ℝ) : Set Ω :=
  ⋃ n : ℕ, {ω | level α γ F δ (1+(Unified.Tail.clock α r (time r s δ) R ω).toReal) <
    |normalizedInc X r s α γ D (grid δ n) ω|}

theorem B_meas_fixed (hx : Adapted F X) (hs : 0 < s) {v : ℝ≥0} (hv : (v:ℝ) < D) :
    Measurable (B X r s α γ D v) := by
  have he : B X r s α γ D v = fun ω => scale s (k α γ) *
      evolve (X (time r s v) ω) (pole r s D-time r s v) 0 := funext (B_eq X r α γ hs hv)
  rw [he]
  have hpair : Measurable (fun ω => (X (time r s v) ω, pole r s D - time r s v, (0:ℝ))) :=
    ((hx (time r s v)).mono (F.le _) le_rfl).prodMk measurable_const
  exact measurable_const.mul (Absorption.joint_heat.comp (f:=fun ω => (X (time r s v) ω,pole r s D-time r s v,(0:ℝ))) hpair)

theorem normalizedInc_meas (hx : Adapted F X) (hs : 0 < s) {v : ℝ≥0} (hv : (v:ℝ) < D) (hD : 0 < D) :
    Measurable (normalizedInc X r s α γ D v) := by
  unfold normalizedInc
  apply (B_meas_fixed hx hs hv).sub (B_meas_fixed hx hs (v:=0) hD) |>.div
  exact (initial_meas hx r hs α γ hD).mono (F.le _) le_rfl

theorem gridFailure_meas (hx : Adapted F X) (hs : 0 < s) (hD : (δ:ℝ) < D)
    {R : ℝ≥0 → Ω → ℝ → ℝ} (hR : Unified.Tail.Pred F R) (F₀ : ℝ) :
    MeasurableSet (gridFailure X r s δ α γ D F₀ R) := by
  unfold gridFailure
  apply MeasurableSet.iUnion
  intro n
  apply measurableSet_lt
  · have hm : Measurable (fun ω => 1+(Unified.Tail.clock α r (time r s δ) R ω).toReal) := measurable_const.add (hR.clock α r (time r s δ)).ennreal_toReal
    have hh := hm.pow_const (K α γ)
    exact measurable_const.mul hh
  · exact (normalizedInc_meas hx hs (lt_of_le_of_lt (NNReal.coe_le_coe.mpr (min_le_right ..)) hD)
      (δ.val_nonneg.trans_lt hD)).norm

theorem failure_grid_ae (hs : 0 < s) (hD : (δ:ℝ) < D)
    (hp : SchemePath d c γ μ X u) (hQ : Q ≪ P)
    (R : ℝ≥0 → Ω → ℝ → ℝ) (F₀ : ℝ) :
    failure X r s δ α γ D F₀ R =ᵐ[Q] gridFailure X r s δ α γ D F₀ R := by
  filter_upwards [hQ.ae_le (equation_heat hp.original_equation05)] with ω hw
  constructor
  · rintro ⟨v,hv,hbad⟩
    let f := fun t : ℝ≥0 => |(scale s (k α γ) * probe (fun t => X t ω) (pole r s D) 0 t - B X r s α γ D 0 ω)/initial X r s α γ D ω|
    have heq (q : ℝ≥0) (hq : q ≤ δ) : |normalizedInc X r s α γ D q ω| = f (time r s q) := by
      unfold normalizedInc f probe
      rw [B_eq X r α γ hs (lt_of_le_of_lt (NNReal.coe_le_coe.mpr hq) hD)]
    rcases hv.eq_or_lt with heqv|hv
    · obtain ⟨_,⟨n,rfl⟩,hn,hn'⟩ := (denseRange_denseSeq ℝ≥0).exists_between (lt_add_of_pos_right δ one_pos)
      have hg : grid δ n = δ := min_eq_right hn.le
      rw [heqv] at hbad
      exact mem_iUnion.mpr ⟨n,by simpa only [mem_setOf_eq,hg] using hbad⟩
    · let L := level α γ F₀ δ (1+(Unified.Tail.clock α r (time r s δ) R ω).toReal)
      have hpos : 0 < pole r s D := (time r s δ).val_nonneg.trans_lt (time_lt_pole r hs hD)
      have ht : (time r s v:ℝ) < pole r s D := time_lt_pole r hs (lt_of_le_of_lt (NNReal.coe_le_coe.mpr hv.le) hD)
      have hc := (hw.2.2 (pole r s D) hpos 0 (time r s v) ht).1
      have hcf : ContinuousWithinAt f (Ioi (time r s v)) (time r s v) := by
        unfold f
        exact (((hc.const_mul _).sub_const _).div_const _).abs
      have hl : L < f (time r s v) := by rwa [← heq v hv.le]
      have hf : ∀ᶠ t in 𝓝[>] (time r s v), L < f t := hcf.eventually (lt_mem_nhds hl)
      obtain ⟨t,ht,ht'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf
      have hmin : time r s v < min t (time r s δ) := lt_min ht ((time_strict r hs).lt_iff_lt.mpr hv)
      obtain ⟨v',hv'⟩ := covered hs (le_self_add.trans hmin.le)
      have hv'' : v < v' := (time_strict r hs).lt_iff_lt.mp (hv' ▸ hmin)
      have hvδ : v' ≤ δ := (time_strict r hs).le_iff_le.mp (hv'.trans_le (min_le_right ..))
      obtain ⟨_,⟨n,rfl⟩,hn,hn'⟩ := (denseRange_denseSeq ℝ≥0).exists_between hv''
      have hgrid : grid δ n = denseSeq ℝ≥0 n := min_eq_left (hn'.le.trans hvδ)
      have hbad' : L < f (time r s (denseSeq ℝ≥0 n)) := ht' ⟨(time_strict r hs).lt_iff_lt.mpr hn,
        ((time_strict r hs).lt_iff_lt.mpr hn').trans_le (hv'.trans_le (min_le_left ..))⟩
      refine mem_iUnion.mpr ⟨n,?_⟩
      change L < |normalizedInc X r s α γ D (grid δ n) ω|
      rw [hgrid,heq _ (hn'.le.trans hvδ)]
      exact hbad'
  · intro hw
    obtain ⟨n,hn⟩ := mem_iUnion.mp hw
    exact ⟨grid δ n,min_le_right ..,hn⟩

end Unified.BiasedShift
