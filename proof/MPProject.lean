import MPNodes
import MPBlock
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace AnyRank.MP
open Unified Unified.Conv Unified.Theory10 Unified.Group16Stop
open Delayed
set_option maxHeartbeats 600000

open SheTheorem Unified.Couple.Lip
open OrderChain.Rank (H)
open scoped AnyRank.Stability

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
 (P : Measure Ω) [IsProbabilityMeasure P]

theorem project {f : (Ω × ℝ) → ℝ → ℝ} {b : ℝ}
    (mf : Measurable (Function.uncurry f)) (bd : ∀ z r, ‖f z r‖ ≤ b)
    (hp : ∀ r, Measurable[(F r.toNNReal).prod (borel ℝ)] (fun z => f z r)) :
    ∃ w : ScalarField Ω, PredictableField F w ∧
      ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume : Measure ℝ), 0 < r → ∀ᵐ y ∂volume, w r.toNNReal ω y = f (ω,y) r := by
  have aux (n : ℕ) (j : ℤ) := past_average (μ:=P.prod (volume : Measure ℝ))
    (ν:=volume.restrict (Ioc (low n j - δ n) (low n j)))
    (MeasurableSpace.prod_mono (F.le (low n j).toNNReal) le_rfl)
    mf bd (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using
      (hp r).mono (MeasurableSpace.prod_mono (F.mono (Real.toNNReal_mono hr.2)) le_rfl) le_rfl)
  choose c mc hc using aux
  let u := fun n (j : ℤ) (s : ℝ≥0) ω y =>
    (Ioc (low n j).toNNReal (high n j).toNNReal).indicator (fun _ => c n j (ω,y) / δ n) s
  have mu (n j) : PredictableField F (u n j) :=
    block _ _ ((mc n j).div measurable_const)
  let w : ScalarField Ω := fun s ω y => limsup (fun n => ∑' j : ℤ, u n j s ω y) atTop
  have mw : PredictableField F w := by
    unfold PredictableField w
    apply Measurable.limsup
    intro n
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.tsum (f:=fun j (x : (ℝ≥0 × Ω) × ℝ) => u n j x.1.1 x.1.2 x.2) (mu n)
  refine ⟨w,mw,?_⟩

  have hcc : ∀ᵐ z ∂P.prod (volume : Measure ℝ), ∀ n j,
      c n j z = ∫ r in Ioc (low n j - δ n) (low n j), f z r :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hc n)
  filter_upwards [Measure.ae_ae_of_ae_prod hcc] with ω hω
  have mt : Tail.Pred F w := mw
  have mw' : Measurable (fun p : ℝ × ℝ => w p.1.toNNReal ω p.2) :=
    (slice_meas mt ω)
  have mf' : Measurable (fun p : ℝ × ℝ => f (ω,p.2) p.1) :=
    mf.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  have ms : MeasurableSet {p : ℝ × ℝ | 0 < p.1 → w p.1.toNNReal ω p.2 = f (ω,p.2) p.1} := by
    simp only [imp_iff_not_or]
    exact (measurable_fst (measurableSet_Ioi (a:=(0:ℝ)))).compl.union (measurableSet_eq_fun mw' mf')
  suffices ∀ᵐ r ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ),
      0 < r → w r.toNNReal ω y = f (ω,y) r from
    this.mono fun _ hr h => hr.mono fun _ hy => hy h
  apply (Measure.ae_ae_comm (p:=fun r y => 0 < r → w r.toNNReal ω y = f (ω,y) r) ms).mpr
  filter_upwards [hω] with y hy
  have my : Measurable (f (ω,y)) := mf.comp (measurable_const.prodMk measurable_id)
  filter_upwards [almost my (bd (ω,y))] with r hr h
  apply Tendsto.limsup_eq
  apply (hr (fun n => low n (ix n r)) δ (small 0) dp (fun n => close n r)).congr'
  filter_upwards with n
  have hi (j : ℤ) : r.toNNReal ∈ Ioc (low n j).toNNReal (high n j).toNNReal ↔ ix n r = j := by
    rw [pick,mem_Ioc,mem_Ioc,Real.toNNReal_lt_toNNReal_iff h,Real.toNNReal_le_toNNReal_iff_of_pos h]
  rw [tsum_eq_single (ix n r)]
  · unfold u Delayed.average
    rw [indicator_of_mem ((hi _).mpr rfl),hy]
  exact fun j hj => indicator_of_notMem (fun h' => hj ((hi j).mp h').symm) _
#print axioms project
