import BallL2
import Unified.Theory12.LocalRays

/-! Test scalarization with countably chosen balls lying entirely in the past. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal InnerProductSpace
namespace Unified.Local20.DC30
open scoped Unified.Conv
open Past (Plane center radius radius_pos center_close)
open Unified.Theory12 (frame window_pred row lineStart)

def probeAt (n : ℕ) (q : Plane) : Conv.Space :=
  (volume.real (closedBall q (radius n)))⁻¹ •
    indicatorConstLp (s := closedBall q (radius n)) 2 measurableSet_closedBall measure_closedBall_lt_top.ne (1:ℝ)

def probe (n : ℕ) (p : Plane) : Conv.Space := probeAt n (center n p)

theorem probe_eq (n : ℕ) (p : Plane) (Y : Conv.Space) :
    ⟪probe n p,Y⟫_ℝ = mean n p Y := by
  rw [probe,probeAt,real_inner_smul_left,L2.inner_indicatorConstLp_one]
  rfl

theorem probe_meas (n : ℕ) : Measurable (probe n) := by
  classical
  let G := fun i (_ : Plane) => probeAt n (denseSeq Plane i)
  have hg (i) : Measurable (G i) := measurable_const
  apply Measurable.find (p := fun i p => denseSeq Plane i ∈ Past.window n p)
    hg _ (fun p => Past.found n p)
  intro i
  exact ((measurableSet_lt (measurable_fst.sub measurable_const) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_fst.sub measurable_const))).inter
      ((measurableSet_lt (measurable_snd.sub measurable_const) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_snd.add measurable_const)))

theorem probe_limit (Y : Conv.Space) :
    ∀ᵐ p ∂volume, Tendsto (fun n => ⟪probe n p,Y⟫_ℝ) atTop (𝓝 (Y p)) := by
  have hl := IsUnifLocDoublingMeasure.ae_tendsto_average volume
    ((Lp.memLp Y).locallyIntegrable (by norm_num)) 3
  have ht : Tendsto radius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall radius_pos⟩
  filter_upwards [hl] with p hp
  have hv := hp (fun n => center n p) radius ht (Eventually.of_forall fun n => center_close n p)
  refine hv.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [probe_eq,setAverage_eq,smul_eq_mul]
  rfl

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Ω → Field} {μ : FiniteMeasure ℝ}
    {N : ℝ≥0 → Ω → Conv.Space}

theorem raw_output (px : Tail.Pred F (readField X)) (hn : Measurable (N 1))
    (hx : RawMild P (fun _ => Conv.init 1 μ) N X) :
    ∀ᵐ p ∂volume, p ∈ Theory12.slab 1 →
      ∀ᵐ ω ∂P, Tendsto (fun n => ⟪probe n p,N 1 ω⟫_ℝ) atTop
        (𝓝 (row (frame 1 (unitInput X)) p ω - lineStart μ p)) := by
  let U (z : Ω × Plane) := row (frame 1 (unitInput X)) z.2 z.1 - Conv.init 1 μ z.2
  have hu : Measurable U :=
    ((window_pred 1 (unit_pred px)).measurable_zeroExtend.comp
      (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))).sub
        ((Lp.stronglyMeasurable (Conv.init 1 μ)).measurable.comp measurable_snd)
  let d (n : ℕ) (z : Ω × Plane) := dist ⟪probe n z.2,N 1 z.1⟫_ℝ (U z)
  have hd (n) : Measurable (d n) :=
    ((show Continuous (fun w : Conv.Space × Conv.Space => ⟪w.1,w.2⟫_ℝ) by fun_prop).measurable.comp
      (((probe_meas n).comp measurable_snd).prodMk (hn.comp measurable_fst))).dist hu
  have hl : ∀ᵐ z ∂P.prod slab, Tendsto (fun n => d n z) atTop (𝓝 0) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto _ hd)).mpr
    filter_upwards [hx] with ω hw
    filter_upwards [hw,slab_interior,ae_mono slab_le (probe_limit (N 1 ω)),
      ae_mono slab_le (Lp.coeFn_add (Conv.init 1 μ) (N 1 ω))] with p hp ht hy ha
    have he : U (ω,p) = N 1 ω p := by
      change frame 1 (unitInput X) (p.1,ω,p.2) - Conv.init 1 μ p = _
      rw [unit_val X ω ht,← hp,ha,Pi.add_apply,add_sub_cancel_left]
    simp only [d,he]
    exact tendsto_iff_dist_tendsto_zero.mp hy
  have h := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hl)
  have h' := h.and (init_slab μ)
  rw [← Past.domain_vol] at h'
  filter_upwards [(ae_restrict_iff' Past.domain_meas).mp h'] with p hp
  intro ht
  obtain ⟨hq,he⟩ := hp ⟨⟨ht.1.1.le,ht.1.2.le⟩,mem_univ _⟩
  filter_upwards [hq] with ω hw
  change Conv.init 1 μ p = lineStart μ p at he
  rw [← he]
  exact tendsto_iff_dist_tendsto_zero.mpr hw

end Unified.Local20.DC30
end
#check Unified.Local20.DC30.raw_output
#print axioms Unified.Local20.DC30.raw_output
