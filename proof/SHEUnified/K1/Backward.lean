import Bare.Replay
import Unified.MildIdentities
import Unified.ConvWalsh
import Unified.ConvStableLinear
import Unified.ConvStable
import Unified.TailJumpLocal
import Unified.TailGood
import Unified.MildRestart
import Unified.BridgeCompensated
import Unified.Ucp
import Unified.Clock
import SheTheorem.LocalIntegral
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim

/-!
K1. Scalar stopped-clock approximation and backward duality.
The auxiliary lemmas are namespaced ports of the existing 05, 11, 09
and Reuse.JumpStop proofs (source digests in ports.json). The single
module imports only the unified base and Mathlib. For the stable branch
we construct the rectangle sums directly from the original PRM.
-/

/- Stopped Walsh read from LocalIntegral -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
open SheTheorem
namespace Unified.K1.Gauss.HeatGrid
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {H : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
    (W : WhiteNoise P F) (h : PredictableField F H) (hL : LocallySquareIntegrable P H)
    (hτ : IsStoppingTime F τ)
    (hf : MemLp (zeroExtendField (stopField τ H)) 2 (volume.prod (P.prod volume)))

/-- The two orders of stopping give identical fields. -/
theorem stopField_comm (τ σ : Ω → WithTop ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    stopField τ (stopField σ H) = stopField σ (stopField τ H) := by
  funext t ω x
  simp only [stopField]
  split_ifs <;> simp_all

/-- Whenever a stopped integrand belongs to L², the stopped local integral
is its ordinary integral. No integrability beyond the stop is required. -/
theorem stopped_localIntegral_ae (t : ℝ≥0) :
    stoppedProcess (localIntegral W h hL) τ t =ᵐ[P]
      (integralUpTo W (h.stopField hτ) hf t : Ω → ℝ) := by
  let X := localIntegral W h hL
  obtain ⟨Y,_,hy0,hc⟩ := exists_continuous_integral_martingale W (h.stopField hτ) hf
  have hy (s) := (hy0 s).trans (integralProcess_ae W (h.stopField hτ) hf s).symm
  have hx := (localIntegral_spec W h hL).1
  have he (n : ℕ) :
      stoppedProcess (stoppedProcess X (energyStop H n)) τ t =ᵐ[P]
        stoppedProcess Y (energyStop H n) t := by
    let hn := h.isStoppingTime_energyStop n
    have e : integralUpTo W ((h.stopField hn).stopField hτ)
        (stopField_memLp hτ (h.memLp_energyStop n)) t =
        integralUpTo W ((h.stopField hτ).stopField hn) (stopField_memLp hn hf) t := by
      congr 1
      exact stopField_comm _ _ _
    have h₁ := integralUpTo_stopped_ae W (h.stopField hn) (h.memLp_energyStop n) hτ
      (hx.2 n) (continuous_stopped_path (energyStop H n) hx.1) t
    rw [e] at h₁
    exact h₁.symm.trans (integralUpTo_stopped_ae W (h.stopField hτ) hf hn hy hc t)
  refine EventuallyEq.trans ?_ (hy t)
  filter_upwards [(hL.isLocalizingSequence h).tendsto_top,ae_all_iff.mpr he] with ω hm ha
  obtain ⟨n,hn⟩ := (hm.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  have he' := ha n
  rw [stoppedProcess_stoppedProcess,inf_comm,← stoppedProcess_stoppedProcess,
    stoppedProcess_eq_of_le hn.le,stoppedProcess_eq_of_le hn.le] at he'
  exact he'
end Unified.K1.Gauss.HeatGrid
end
end

/- 05 / Field -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1.Gauss.HeatGrid
open Unified.Tail

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} {b : HilbertBasis ι ℝ E} {H K : ℝ≥0 → Ω → ℝ → E} {T : ℝ≥0}
    [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {M N : ℝ≥0 → Ω → E}

abbrev space (P : Measure Ω) := (volume : Measure ℝ).prod (P.prod (volume : Measure ℝ))

def energy (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ → E) : ℝ≥0∞ :=
  ∫⁻ p, ‖zeroExtendField (fun s ω y => ‖H s ω y‖) p‖ₑ ^ 2 ∂space P

def scalarSq (P : Measure Ω) (f : ℝ≥0 → Ω → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ‖zeroExtendField f p‖ₑ ^ 2 ∂space P

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem squares {f : ℝ × Ω × ℝ → ℝ} (hf : MemLp f 2 (space P)) :
    (∫⁻ p, ‖f p‖ₑ ^ 2 ∂space P) = eLpNorm f 2 (space P) ^ 2 := by
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf.aestronglyMeasurable).symm

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    in
theorem parseval [Countable ι] (P : Measure Ω) (b : HilbertBasis ι ℝ E) (p : Pred F H) :
    energy P H = ∑' i, scalarSq P (component b H i) := by
  unfold scalarSq
  rw [← lintegral_tsum (fun i => (((component_pred b p i).measurable_zeroExtend.eNorm.pow_const
    (2:ℕ))).aemeasurable)]
  refine lintegral_congr fun z => ?_
  by_cases hz : 0 ≤ z.1
  · simpa only [zeroExtendField,ite_eq_left hz,component,eNorm_norm] using
      (b.tsum_eNorm_inner_sq (H z.1.toNNReal z.2.1 z.2.2)).symm
  · simp [zeroExtendField,hz]

def grid (r : GridRep P F) : ℝ≥0 → Ω → ℝ → ℝ := fun t => r.grid.field r.data t

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem grid_zero (r : GridRep P F) :
    zeroExtendField (grid r) = r.grid.productField r.data := by
  funext z
  by_cases h : 0 ≤ z.1
  · simp [zeroExtendField,h,grid,Real.coe_toNNReal _ h,ElementaryGrid.productField]
  · have hn (i) : z.1 ∉ Ioc (r.grid.left i : ℝ) (r.grid.right i : ℝ) :=
      fun hz => h ((r.grid.left i).2.trans hz.1.le)
    simp [zeroExtendField,h,ElementaryGrid.productField,ElementaryGrid.field,hn]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem grid_mem (r : GridRep P F) : MemLp (zeroExtendField (grid r)) 2 (space P) := by
  rw [grid_zero]; exact r.grid.field_memLp r.data

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem scalar_dense {f : ℝ≥0 → Ω → ℝ → ℝ} (p : PredictableField F f)
    (g : MemLp (zeroExtendField f) 2 (space P)) :
    ∃ r : ℕ → GridRep P F, Tendsto (fun k => scalarSq P (grid (r k) - f)) atTop (𝓝 0) := by
  have hx := p.mem_closure g
  change g.toLp _ ∈ closure (range (GridRep.field (P := P) (F := F))) at hx
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp hx
  choose r hr using hu
  have h : Tendsto (fun n => (r n).field) atTop (𝓝 (g.toLp _)) := by simpa only [hr] using hl
  have a := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (r n).grid.field_memLp (r n).data)
    _ g).mp h
  have e (k) : zeroExtendField (grid (r k) - f) =
      (r k).grid.productField (r k).data - zeroExtendField f := by
    rw [← grid_zero]
    funext z
    simp only [zeroExtendField,Pi.sub_apply]
    split_ifs <;> simp
  refine ⟨r,?_⟩
  have he (n : ℕ) := squares (((r n).grid.field_memLp (r n).data).sub g)
  simp only [scalarSq,e,he]
  simpa [Function.comp_def,space] using (ENNReal.continuous_pow 2).continuousAt.tendsto.comp a

structure Mesh (P : Measure Ω) (F : Filtration ℝ≥0 m) (ι : Type*) where
  dirs : Finset ι
  cells : ι → GridRep P F

def input (b : HilbertBasis ι ℝ E) (a : Mesh P F ι) (s : ℝ≥0) (ω : Ω) (y : ℝ) : E :=
  ∑ i ∈ a.dirs, grid (a.cells i) s ω y • b i

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] [CompleteSpace E] in
theorem input_pred (b : HilbertBasis ι ℝ E) (a : Mesh P F ι) : Pred F (input b a) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  apply Finset.measurable_fun_sum
  intro i _
  have h : PredictableField F (grid (a.cells i)) := (a.cells i).grid.predictable_field (a.cells i).data
  exact Measurable.smul h measurable_const

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem coord_input [DecidableEq ι] (b : HilbertBasis ι ℝ E) (a : Mesh P F ι) (i : ι) :
    component b (input b a) i = if i ∈ a.dirs then grid (a.cells i) else 0 := by
  funext s ω y
  simp only [component,input,inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
  simp [mul_ite,Finset.sum_ite_eq,ite_apply]


end Unified.K1.Gauss.HeatGrid
end
end

/- 05 / Dense -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1.Gauss.HeatGrid
open Unified.Tail

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} {b : HilbertBasis ι ℝ E} {H K : ℝ≥0 → Ω → ℝ → E} {T : ℝ≥0}
    [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {M N : ℝ≥0 → Ω → E}

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] [CompleteSpace E]
    [InnerProductSpace ℝ E] in
theorem pred_sub (p : Pred F H) (q : Pred F K) : Pred F (H-K) :=
  Measurable.sub p q

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem expand [Countable ι] (p : Pred F H) (b : HilbertBasis ι ℝ E) (a : Mesh P F ι) :
    energy P (input b a - H) =
      (∑ i ∈ a.dirs, scalarSq P (grid (a.cells i) - component b H i)) +
      ∑' i : {i // i ∉ a.dirs}, scalarSq P (component b H i.val) := by
  classical
  rw [parseval P b (pred_sub (input_pred b a) p),← sum_add_tsum_compl a.dirs]
  have e (i) : component b (input b a - H) i =
      component b (input b a) i - component b H i := by
    funext s ω y
    simp only [component,Pi.sub_apply,inner_sub_right]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [e,coord_input,ite_eq_left hi]
  · apply tsum_congr
    intro i
    rw [e,coord_input,ite_eq_right (show i.val ∉ a.dirs from i.property),zero_sub]
    apply lintegral_congr
    intro z
    simp only [zeroExtendField,Pi.neg_apply]
    split_ifs <;> simp

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem dense [Countable ι] (b : HilbertBasis ι ℝ E) (p : Pred F H) (f : energy P H ≠ ∞)
    (g : ∀ i, MemLp (zeroExtendField (component b H i)) 2 (space P)) :
    ∃ a : ℕ → Mesh P F ι, Tendsto (fun k => energy P (input b (a k) - H)) atTop (𝓝 0) := by
  classical
  choose r hr using fun i => scalar_dense (component_pred b p i) (g i)
  rw [parseval P b p] at f
  have ht := ENNReal.tendsto_tsum_compl_atTop_zero f
  have choose_one (n : ℕ) : ∃ a : Mesh P F ι, energy P (input b a - H) ≤
      (n : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞)⁻¹ := by
    have hpos : 0 < (n : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)
    obtain ⟨u,hu⟩ := (ENNReal.tendsto_nhds_zero.mp ht _ hpos).exists
    have hsum : Tendsto (fun k => ∑ i ∈ u, scalarSq P (grid (r i k) - component b H i))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum u (fun i _ => hr i)
    obtain ⟨k,hk⟩ := (ENNReal.tendsto_nhds_zero.mp hsum _ hpos).exists
    refine ⟨⟨u,fun i => r i k⟩,?_⟩
    rw [expand p]
    exact add_le_add hk hu
  choose a ha using choose_one
  have z := ENNReal.tendsto_inv_nat_nhds_zero
  refine ⟨a,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) ha⟩
  simpa using z.add z

end Unified.K1.Gauss.HeatGrid
end
end

/- 05 / Stop -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1.Gauss.HeatGrid
open Unified.Tail

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} {b : HilbertBasis ι ℝ E} {H K : ℝ≥0 → Ω → ℝ → E} {T : ℝ≥0}
    [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {M N : ℝ≥0 → Ω → E}

def cut (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (n : ℕ) (ω : Ω) :=
  min (Scalar.stop 0 T H n ω) (T : WithTop ℝ≥0)

def layer (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (n : ℕ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if 0 < s ∧ (s : WithTop ℝ≥0) ≤ cut T H n ω then H s ω y else 0

omit [F.IsComplete P] [IsProbabilityMeasure P] [CompleteSpace E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] in
theorem cut_time (p : Pred F H) (T : ℝ≥0) (n : ℕ) : IsStoppingTime F (cut T H n) :=
  (Scalar.stop_time p 0 T n).min_const T

omit [F.IsComplete P] [IsProbabilityMeasure P] [CompleteSpace E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] in
theorem layer_pred (p : Pred F H) (T : ℝ≥0) (n : ℕ) : Pred F (layer T H n) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.ite (measurable_fst (β := ℝ) (predictable_stochasticInterval
    (cut_time p T n))) p measurable_const

omit m [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem layer_component (b : HilbertBasis ι ℝ E) (H : ℝ≥0 → Ω → ℝ → E) (T : ℝ≥0)
    (n : ℕ) (i : ι) :
    component b (layer T H n) i = stopField (cut T H n) (Scalar.test 0 T H (b i)) := by
  funext s ω y
  simp only [component,layer,stopField,Scalar.test,timeWindow,cut,le_min_iff,
    WithTop.coe_le_coe,mem_Ioc]
  split_ifs <;> simp_all

omit [F.IsComplete P] [CompleteSpace E] [InnerProductSpace ℝ E] [SecondCountableTopology E] in
theorem layer_energy (p : Pred F H) (T : ℝ≥0) (n : ℕ) :
    energy P (layer T H n) ≤ (n : ℝ≥0∞) := by
  have e : (fun s ω y => ‖layer T H n s ω y‖) =
      stopField (Scalar.stop 0 T H n) (Scalar.control 0 T H) := by
    funext s ω y
    simp only [layer,stopField,Scalar.control,timeWindow,cut,le_min_iff,WithTop.coe_le_coe,mem_Ioc]
    split_ifs <;> simp_all
  unfold energy
  rw [e]
  simpa only [eNorm_pow,Scalar.stop] using
    (Scalar.control_pred p 0 T).stopped_totalEnergy_le (P := P) n

omit [F.IsComplete P] [CompleteSpace E] [SecondCountableTopology E] in
theorem layer_mem (p : Pred F H) (b : HilbertBasis ι ℝ E) (T : ℝ≥0) (n : ℕ) (i : ι) :
    MemLp (zeroExtendField (component b (layer T H n) i)) 2 (space P) := by
  rw [layer_component,← stopField_stopField
    (σ := cut T H n) (τ := Scalar.stop 0 T H n) (fun _ => min_le_left ..)]
  exact stopField_memLp (cut_time p T n) (Scalar.stop_mem p 0 T _ n)

omit [F.IsComplete P] in
theorem approximate [Countable ι] (b : HilbertBasis ι ℝ E) (p : Pred F H) (T : ℝ≥0) (n : ℕ) :
    ∃ a : ℕ → Mesh P F ι, Tendsto (fun k => energy P (input b (a k) - layer T H n)) atTop (𝓝 0) :=
  dense b (layer_pred p T n)
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (layer_energy p T n)) (layer_mem p b T n)

omit [F.IsComplete P] [F.IsRightContinuous] [CompleteSpace E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] in
theorem mean_clock (p : Pred F H) (T : ℝ≥0) :
    (∫⁻ ω, clock 2 0 T H ω ∂P) ≤ energy P H := by
  have h : PredictableField F (fun s ω y => ‖H s ω y‖) := Measurable.comp measurable_norm p
  unfold energy space
  simp_rw [← eNorm_pow]
  rw [h.totalEnergy_eq]
  refine lintegral_mono fun ω => ?_
  rw [clock_two,Unified.Tail.windowEnergy]
  refine le_trans (b := ∫⁻ s in Ioc (0:ℝ) T, ∫⁻ y : ℝ,
    ‖zeroExtendField (fun t w x => ‖H t w x‖) (s,ω,y) ^ 2‖ₑ)
    ?_ (lintegral_mono_set (subset_univ _) |>.trans_eq (by rw [Measure.restrict_univ]))
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' : 0 ≤ s := hs.1.le
  simp only [zeroExtendField,ite_eq_left hs',eNorm_pow,eNorm_norm]

end Unified.K1.Gauss.HeatGrid
end
end

/- 05 / Grid -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1.Gauss.HeatGrid
open Unified.Tail

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} {b : HilbertBasis ι ℝ E} {H K : ℝ≥0 → Ω → ℝ → E} {T : ℝ≥0}
    [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {M N : ℝ≥0 → Ω → E}

/-- Actual spatial-cell sums, with the same continuous version of W on all cells. -/
def run (b : HilbertBasis ι ℝ E) (W : WhiteNoise P F) (T : ℝ≥0) (a : Mesh P F ι)
    (t : ℝ≥0) (ω : Ω) :=
  ∑ i ∈ a.dirs, (Real.sqrt 2 *
    gridNoisePath W (a.cells i).grid (a.cells i).data ω (min T t)) • b i

omit [F.IsComplete P] [F.IsRightContinuous] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] in
theorem run_cont (b : HilbertBasis ι ℝ E) (W : WhiteNoise P F) (T : ℝ≥0)
    (a : Mesh P F ι) (ω : Ω) : Continuous (fun t => run b W T a t ω) := by
  unfold run
  apply continuous_finsetSum
  intro i _
  exact (continuous_const.mul ((gridNoisePath_continuous W _ _ ω).comp
    (continuous_const.min continuous_id))).smul continuous_const

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem grid_read (W : WhiteNoise P F) (r : GridRep P F) (T t : ℝ≥0) :
    let p : PredictableField F (grid r) := r.grid.predictable_field r.data
    (fun ω => gridNoisePath W r.grid r.data ω (min T t)) =ᵐ[P]
      ⇑(integralUpTo W (p.timeWindow 0 T) (timeWindow_memLp (grid_mem r) 0 T) t) := by
  intro p
  let a : GridRep P F :=
    ⟨r.count,r.grid.clipped 0 (min T t),r.grid.clippedData 0 (min T t) r.data⟩
  have e : integralUpTo W (p.timeWindow 0 T) (timeWindow_memLp (grid_mem r) 0 T) t =
      a.value W := by
    apply predictableIntegral_grid
    filter_upwards with z
    change zeroExtendField _ z = (r.grid.clipped 0 (min T t)).field _ z.1 z.2.1 z.2.2
    rw [r.grid.clipped_field 0 _ bot_le]
    by_cases hz : 0 ≤ z.1
    · simp only [zeroExtendField,ite_eq_left hz,timeWindow,mem_Ioc,grid,
        ← NNReal.coe_lt_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ hz,
        indicator,NNReal.coe_min,le_min_iff]
      split_ifs <;> simp_all
      grind
    · simp [zeroExtendField,hz,indicator,mem_Ioc,(lt_of_not_ge hz).not_gt]
  rw [e]
  exact (gridNoisePath_ae W r.grid r.data _).trans (a.grid.memLp_integral a.data W).coeFn_toLp.symm

def Reads (W : WhiteNoise P F) (f : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (X : Ω → ℝ) : Prop :=
  ∃ (p : PredictableField F f) (g : MemLp (zeroExtendField f) 2 (space P)),
    ∀ᵐ ω ∂P, X ω = Real.sqrt 2 * integralUpTo W p g t ω

omit [F.IsComplete P] [F.IsRightContinuous] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] in
theorem read (b : HilbertBasis ι ℝ E) (W : WhiteNoise P F) (T : ℝ≥0)
    (a : Mesh P F ι) (i : ι) (t : ℝ≥0) :
    Reads W (timeWindow 0 T (component b (input b a) i)) t
      (fun ω => ⟪b i,run b W T a t ω⟫_ℝ) := by
  classical
  rw [coord_input]
  by_cases hi : i ∈ a.dirs
  · rw [ite_eq_left hi]
    let r := a.cells i
    have hp : PredictableField F (grid r) := r.grid.predictable_field r.data
    refine ⟨hp.timeWindow 0 T,timeWindow_memLp (grid_mem r) 0 T,?_⟩
    filter_upwards [grid_read W r T t] with ω hw
    simp only [run,inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
    simp only [mul_ite,mul_zero,mul_one,Finset.sum_ite_eq,ite_eq_left hi]
    unfold r at hw
    rw [hw]
  · rw [ite_eq_right hi,show timeWindow 0 T (0 : ℝ≥0 → Ω → ℝ → ℝ) = 0 by
      funext s ω y; simp [timeWindow]]
    have p : PredictableField F (0 : ℝ≥0 → Ω → ℝ → ℝ) := measurable_const
    have f : MemLp (zeroExtendField (0 : ℝ≥0 → Ω → ℝ → ℝ)) 2 (space P) := by
      rw [show zeroExtendField (0 : ℝ≥0 → Ω → ℝ → ℝ) = 0 by funext z; simp [zeroExtendField]]
      exact MemLp.zero
    refine ⟨p,f,?_⟩
    have hz : integralUpTo W p f t = 0 := by
      apply norm_eq_zero.mp
      rw [integralUpTo,norm_predictableIntegral]
      apply norm_eq_zero.mpr
      apply Lp.ext
      filter_upwards [(timeWindow_memLp f 0 t).coeFn_toLp,Lp.coeFn_zero ℝ 2 (space P)] with z ha hb
      rw [ha,hb]
      simp [zeroExtendField,timeWindow]
    rw [hz]
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hw
    simp only [run,inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
    simp [mul_ite,Finset.sum_ite_eq,hi]

end Unified.K1.Gauss.HeatGrid
end
end

/- 05 / Match -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1.Gauss.HeatGrid
open Unified.Tail

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} {b : HilbertBasis ι ℝ E} {H K : ℝ≥0 → Ω → ℝ → E} {T : ℝ≥0}
    [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {M N : ℝ≥0 → Ω → E}

variable {p : Pred F H} {hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞}

theorem stopped_read (j : Walsh W b p hf M) (n : ℕ) (i : ι) (t : ℝ≥0) :
    Reads W (timeWindow 0 T (component b (layer T H n) i)) t
      (fun ω => ⟪b i,stoppedProcess M (cut T H n) t ω⟫_ℝ) := by
  have e : timeWindow 0 T (component b (layer T H n) i) = component b (layer T H n) i := by
    funext s ω y
    simp only [component,layer,timeWindow,mem_Ioc,cut,le_min_iff,WithTop.coe_le_coe]
    split_ifs <;> simp_all
  rw [e,layer_component]
  have g := layer_mem (P := P) p b T n i
  rw [layer_component] at g
  let q := Scalar.test_pred p 0 T (b i)
  let l := Scalar.test_local hf (b i)
  refine ⟨q.stopField (cut_time p T n),g,?_⟩
  filter_upwards [j.2.2,stopped_localIntegral_ae W q l (cut_time p T n) g t] with ω hω hstop
  exact (hω i _).trans (congrArg (Real.sqrt 2 * ·) hstop)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem Reads.sub {f g : ℝ≥0 → Ω → ℝ → ℝ} {t : ℝ≥0} {X Y : Ω → ℝ}
    (h : Reads W f t X) (k : Reads W g t Y) : Reads W (f-g) t (X-Y) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := k
  have r : PredictableField F (f-g) := Measurable.sub p q
  have hr : MemLp (zeroExtendField (f-g)) 2 (space P) := by
    rw [show zeroExtendField (f-g) = zeroExtendField f - zeroExtendField g by
      funext z; simp only [zeroExtendField,Pi.sub_apply]; split_ifs <;> simp]
    exact hp.sub hq
  have es : integralUpTo W r hr t = integralUpTo W p hp t - integralUpTo W q hq t := by
    unfold integralUpTo predictableIntegral
    rw [← map_sub]
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    change (timeWindow_memLp hr 0 t).toLp _ =
      (timeWindow_memLp hp 0 t).toLp _ - (timeWindow_memLp hq 0 t).toLp _
    rw [← MemLp.toLp_sub]
    apply MemLp.toLp_congr
    filter_upwards with z
    simp only [zeroExtendField,timeWindow,Pi.sub_apply]
    split_ifs <;> simp
  refine ⟨r,hr,?_⟩
  rw [es]
  filter_upwards [ep,eq,Lp.coeFn_sub (integralUpTo W p hp t) (integralUpTo W q hq t)]
    with ω hx hy hu
  rw [Pi.sub_apply,hx,hy,hu,Pi.sub_apply,mul_sub]

theorem Reads.identify {t : ℝ≥0} {X : Ω → ℝ} (i : ι) (j : Walsh W b p hf M)
    (h : Reads W (timeWindow 0 T (component b H i)) t X) :
    ∀ᵐ ω ∂P, X ω = ⟪b i,M t ω⟫_ℝ := by
  obtain ⟨q,g,he⟩ := h
  obtain ⟨Y,y,c⟩ := exists_continuous_integral W q g
  have hy (s) := (y s).trans (integralProcess_ae W q g s).symm
  have hu := localIntegral_eq_continuous_version W q (gaussCoord_local b hf i) g c hy
  filter_upwards [he,hu,j.2.2,hy t] with ω hx hω hj hz
  rw [hx,hj]
  exact congrArg (Real.sqrt 2 * ·) ((hω t).trans hz).symm

theorem match_run [Countable ι] (j : Walsh W b p hf M) (n : ℕ) (a : Mesh P F ι)
    {f : ∀ᵐ ω ∂P, clock 2 0 T (input b a - layer T H n) ω ≠ ∞}
    (k : Walsh W b (pred_sub (input_pred b a) (layer_pred p T n)) f N) :
    ∀ᵐ ω ∂P, ∀ t, run b W T a t ω - stoppedProcess M (cut T H n) t ω = N t ω := by
  have h (i : ι) (t : ℝ≥0) :
      ∀ᵐ ω ∂P, ⟪b i,run b W T a t ω - stoppedProcess M (cut T H n) t ω⟫_ℝ =
        ⟪b i,N t ω⟫_ℝ := by
    have e : timeWindow 0 T (component b (input b a - layer T H n) i) =
        timeWindow 0 T (component b (input b a) i) -
        timeWindow 0 T (component b (layer T H n) i) := by
      funext s ω y
      simp only [timeWindow,component,Pi.sub_apply,inner_sub_right]
      split_ifs <;> simp
    simp_rw [inner_sub_right]
    apply Reads.identify i k
    rw [e]
    exact (read b W T a i t).sub (stopped_read j n i t)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun l =>
    h i (TopologicalSpace.denseSeq ℝ≥0 l)] with ω hw
  have hc : Continuous (fun t => stoppedProcess M (cut T H n) t ω) := by
    apply (j.2.1 ω).comp
    apply continuous_iff_continuousAt.mpr
    intro t
    have hn : min (t : WithTop ℝ≥0) (cut T H n ω) ≠ ⊤ :=
      ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
    exact (WithTop.tendsto_untopA hn).comp
      (WithTop.continuous_coe.continuousAt.tendsto.min tendsto_const_nhds)
  refine congrFun ((TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer
    ((run_cont b W T a ω).sub hc) (k.2.1 ω) (funext fun l => ?_))
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
  exact hw i l

end Unified.K1.Gauss.HeatGrid
end
end

/- 05 / Limit -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1.Gauss.HeatGrid
open Unified.Tail

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} {b : HilbertBasis ι ℝ E} {H K : ℝ≥0 → Ω → ℝ → E} {T : ℝ≥0}
    [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {M N : ℝ≥0 → Ω → E}

variable {p : Pred F H} {hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞} [Countable ι]

/-- The uniform error on the full closed time interval. -/
def gap (T : ℝ≥0) (M N : ℝ≥0 → Ω → E) (ω : Ω) :=
  ⨆ t ≤ T, ‖M t ω - N t ω‖ₑ

omit [F.IsComplete P] in
theorem error_finite (b : HilbertBasis ι ℝ E) (p : Pred F H) (T : ℝ≥0)
    (n : ℕ) (a : Mesh P F ι) : energy P (input b a - layer T H n) ≠ ∞ := by
  classical
  have hl := layer_pred p T n
  rw [expand hl]
  apply ENNReal.add_ne_top.mpr
  constructor
  · apply ENNReal.sum_ne_top.mpr
    intro i _
    have g := (grid_mem (a.cells i)).sub (layer_mem p b T n i)
    have e (f k : ℝ≥0 → Ω → ℝ → ℝ) :
        zeroExtendField (f-k) = zeroExtendField f - zeroExtendField k := by
      funext z
      simp only [zeroExtendField,Pi.sub_apply]
      split_ifs <;> simp
    rw [scalarSq,e,squares g]
    exact ENNReal.pow_ne_top g.eLpNorm_ne_top
  · have he := ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (layer_energy (P := P) p T n)
    rw [parseval P b hl,← sum_add_tsum_compl a.dirs] at he
    exact (ENNReal.add_ne_top.mp he).2

theorem maximal (j : Walsh W b p hf M) (n : ℕ) (a : Mesh P F ι) :
    let D := gap T (run b W T a) (stoppedProcess M (cut T H n))
    AEMeasurable D P ∧ (∫⁻ ω, D ω ^ 2 ∂P) ≤
      ENNReal.ofReal (gaussConst 2) * energy P (input b a - layer T H n) := by
  intro D
  have q := pred_sub (input_pred b a) (layer_pred p T n)
  have fin := (mean_clock (P := P) q T).trans_lt (lt_top_iff_ne_top.mpr (error_finite b p T n a))
  have f := (ae_lt_top (q.clock 2 0 T) fin.ne).mono fun _ h => h.ne
  obtain ⟨N,k⟩ := walsh_exists b W q f
  have he : D =ᵐ[P] peak (size N) T := by
    filter_upwards [match_run j n a k] with ω hω
    simp only [D,gap,hω,peak,size]
  refine ⟨(peak_meas_cadlag k.1 (fun ω => (k.2.1 ω).isCadlag) T).aemeasurable.congr he.symm,?_⟩
  have hz := he.trans (maximum_eq k.zero T).symm
  have hm := k.gaussian_maximal_clock (G := univ) MeasurableSet.univ (q := 2) (by norm_num)
  rw [Measure.restrict_univ] at hm
  simp only [ENNReal.rpow_two,div_self (by norm_num : (2:ℝ) ≠ 0),ENNReal.rpow_one] at hm
  have eq : (fun ω => D ω ^ 2) =ᵐ[P] fun ω => maximum 0 T N ω ^ 2 :=
    hz.mono fun _ h => congrArg (· ^ 2) h
  rw [lintegral_congr_ae eq]
  exact hm.trans (mul_le_mul_right (mean_clock q T) _)

theorem uniform (j : Walsh W b p hf M) (n : ℕ) (a : ℕ → Mesh P F ι)
    (ha : Tendsto (fun k => energy P (input b (a k) - layer T H n)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ ω, gap T (run b W T (a k)) (stoppedProcess M (cut T H n)) ω ^ 2 ∂P)
      atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (gaussConst 2)) ha
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun k => (maximal j n (a k)).2

end Unified.K1.Gauss.HeatGrid
end
end

/- 05 / Prob -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1.Gauss.HeatGrid
open Unified.Tail

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} {b : HilbertBasis ι ℝ E} {H K : ℝ≥0 → Ω → ℝ → E} {T : ℝ≥0}
    [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {M N : ℝ≥0 → Ω → E}

variable {p : Pred F H} {hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞}

omit m [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [InnerProductSpace ℝ E] in
theorem overlap (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (M : ℝ≥0 → Ω → E) {n k : ℕ} (h : n ≤ k) :
    stoppedProcess (stoppedProcess M (cut T H k)) (cut T H n) = stoppedProcess M (cut T H n) :=
  stoppedProcess_stoppedProcess_of_le_right (fun ω => min_le_min
    (energyStop_mono (Scalar.control 0 T H) h ω) le_rfl)

omit [F.IsComplete P] [CompleteSpace E] [InnerProductSpace ℝ E] [SecondCountableTopology E] in
theorem leave (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) :
    Tendsto (fun n => P {ω | cut T H n ω < T}) atTop (𝓝 0) := by
  let S (n : ℕ) := {ω | cut T H n ω < T}
  have hm (n) : MeasurableSet (S n) := F.le T _ ((cut_time p T n).measurableSet_lt T)
  have hS : Antitone S := by
    intro i k hik ω hw
    exact lt_of_le_of_lt (min_le_min
      (energyStop_mono (Scalar.control 0 T H) hik ω) le_rfl) hw
  have h0 : P (⋂ n, S n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [((Scalar.control_local hf).isLocalizingSequence
      (Scalar.control_pred p 0 T)).tendsto_top] with ω hω
    obtain ⟨n,hn⟩ := (hω.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
    exact fun hw => not_lt_of_ge (le_min hn.le le_rfl) (mem_iInter.mp hw n)
  have hl := tendsto_measure_iInter_atTop (μ := P) (fun i => (hm i).nullMeasurableSet)
    hS ⟨0,measure_ne_top _ _⟩
  rw [h0] at hl
  exact hl

variable [Countable ι]

theorem unstop (j : Walsh W b p hf M) (a : ℕ → Mesh P F ι)
    (ha : Tendsto (fun n => energy P (input b (a n) - layer T H n)) atTop (𝓝 0))
    (ε : ℝ≥0∞) (hp : 0 < ε) (he : ε ≠ ∞) :
    Tendsto (fun n => P {ω | ε ≤ gap T (run b W T (a n)) M ω}) atTop (𝓝 0) := by
  let R (n : ℕ) := gap T (run b W T (a n)) (stoppedProcess M (cut T H n))
  have ht : Tendsto (fun n => ∫⁻ ω, R n ω ^ 2 ∂P) atTop (𝓝 0) := by
    have hl := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (gaussConst 2)) ha
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le)
      fun n => (maximal j n (a n)).2
  have hl := ENNReal.Tendsto.mul_const (b := (ε^2)⁻¹) ht
    (Or.inr (ENNReal.inv_ne_top.mpr (pow_ne_zero _ hp.ne')))
  rw [zero_mul] at hl
  have hz := (leave p hf).add hl
  rw [zero_add] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => bot_le) ?_
  intro n
  have hn := (maximal j n (a n)).1
  have bound : P {ω | ε ^ 2 ≤ R n ω ^ 2} ≤ (∫⁻ ω, R n ω ^ 2 ∂P) * (ε ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact meas_ge_le_lintegral_div (hn.pow_const (2:ℕ)) (pow_ne_zero _ hp.ne')
      (ENNReal.pow_ne_top he)
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add le_rfl bound))
  intro ω hw
  by_cases h : cut T H n ω < T
  · exact Or.inl h
  right
  change ε ^ 2 ≤ R n ω ^ 2
  refine pow_le_pow_left₀ zero_le ?_ 2
  change ε ≤ gap T (run b W T (a n)) M ω at hw
  refine le_trans hw (iSup₂_le fun t hT => le_iSup₂_of_le t hT ?_)
  rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hT).trans (not_lt.mp h))]

omit [F.IsComplete P] in
theorem diagonal (b : HilbertBasis ι ℝ E) (p : Pred F H) (T : ℝ≥0) :
    ∃ a : ℕ → Mesh P F ι, Tendsto (fun n => energy P (input b (a n) - layer T H n)) atTop (𝓝 0) := by
  have h (n : ℕ) : ∃ a : Mesh P F ι, energy P (input b a - layer T H n) ≤ (n:ℝ≥0∞)⁻¹ := by
    obtain ⟨u,hu⟩ := approximate (P := P) b p T n
    obtain ⟨k,hk⟩ := (ENNReal.tendsto_nhds_zero.mp hu _
      (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n))).exists
    exact ⟨u k,hk⟩
  choose a ha using h
  exact ⟨a,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ENNReal.tendsto_inv_nat_nhds_zero (fun _ => bot_le) ha⟩

end Unified.K1.Gauss.HeatGrid
end
end

/- 05 / Main -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1.Gauss
open HeatGrid
open Unified.Tail

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} {b : HilbertBasis ι ℝ E} {H K : ℝ≥0 → Ω → ℝ → E} {T : ℝ≥0}
    [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {M N : ℝ≥0 → Ω → E}

/-- All energy levels use the same norm clock and the same continuous trajectory.
The field error is integrated in real time, probability and space, in that order.
The raw mesh sums are clipped only at the deterministic horizon. -/
structure HeatGrid.Limit (W : WhiteNoise P F) (b : HilbertBasis ι ℝ E)
    (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (M : ℝ≥0 → Ω → E) : Prop where
  stopping : ∀ n, IsStoppingTime F (cut T H n)
  budget : ∀ n, HeatGrid.energy P (layer T H n) ≤ (n : ℝ≥0∞)
  predictable : ∀ n, Pred F (layer T H n)
  coordinates : ∀ n i t, Reads W (timeWindow 0 T (component b (layer T H n) i)) t
    (fun ω => ⟪b i,stoppedProcess M (cut T H n) t ω⟫_ℝ)
  grid : ∀ n, ∃ a : ℕ → Mesh P F ι,
    Tendsto (fun k => HeatGrid.energy P (input b (a k) - layer T H n)) atTop (𝓝 0)
  maximal : ∀ n (a : Mesh P F ι),
    (∫⁻ ω, gap T (run b W T a) (stoppedProcess M (cut T H n)) ω ^ 2 ∂P) ≤
      ENNReal.ofReal (gaussConst 2) * HeatGrid.energy P (input b a - layer T H n)
  integral : ∀ n (a : ℕ → Mesh P F ι),
    Tendsto (fun k => HeatGrid.energy P (input b (a k) - layer T H n)) atTop (𝓝 0) →
    Tendsto (fun k => ∫⁻ ω, gap T (run b W T (a k)) (stoppedProcess M (cut T H n)) ω ^ 2 ∂P)
      atTop (𝓝 0)
  compatible : ∀ n k : ℕ, n ≤ k →
    stoppedProcess (stoppedProcess M (cut T H k)) (cut T H n) = stoppedProcess M (cut T H n)
  exhaust : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ t ≤ T, stoppedProcess M (cut T H n) t ω = M t ω
  diagonal : ∃ a : ℕ → Mesh P F ι,
    Tendsto (fun n => HeatGrid.energy P (input b (a n) - layer T H n)) atTop (𝓝 0)
  probability : ∀ a : ℕ → Mesh P F ι,
    Tendsto (fun n => HeatGrid.energy P (input b (a n) - layer T H n)) atTop (𝓝 0) →
    ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ →
      Tendsto (fun n => P {ω | ε ≤ gap T (run b W T (a n)) M ω}) atTop (𝓝 0)

/-- A single family of finite-direction sums on the given W recovers the Walsh
integral, including all its scalar tests, without a global second moment. -/
theorem heat_walsh_elementary_limit [Countable ι] {p : Pred F H}
    {hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞} (j : Walsh W b p hf M) :
    HeatGrid.Limit W b T H M ∧
    (∀ N, Walsh W b p hf N → ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω) ∧
    ∀ x : E, ∃ (q : PredictableField F (Scalar.test 0 T H x))
      (g : LocallySquareIntegrable P (Scalar.test 0 T H x)),
      ∀ᵐ ω ∂P, ∀ t, ⟪x,M t ω⟫_ℝ = Real.sqrt 2 * localIntegral W q g t ω := by
  refine ⟨⟨cut_time p T,layer_energy p T,layer_pred p T,stopped_read j,approximate b p T,
    fun n a => (HeatGrid.maximal j n a).2,uniform j,fun _ _ h => overlap T H M h,?_,
    diagonal b p T,unstop j⟩,fun _ k => j.unique k,fun x => ?_⟩
  · filter_upwards [((Scalar.control_local hf).isLocalizingSequence
      (Scalar.control_pred p 0 T)).tendsto_top] with ω hω
    filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top T))] with n hn t ht
    exact stoppedProcess_eq_of_le (le_min ((WithTop.coe_le_coe.mpr ht).trans hn.le)
      (WithTop.coe_le_coe.mpr ht))
  · rw [Scalar.test_eq]
    exact j.scalarize x

end Unified.K1.Gauss
end
end

/- 11 / Cuts -/
section
/-! A ring of sets which split nonnegative predictable steps. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace ProbabilityTheory Unified.Stable
open scoped NNReal ENNReal Topology symmDiff
namespace Unified.K1.Rect
namespace Rectangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F}
    {a b T : ℝ≥0} {J : Set ℝ}

abbrev Site (Ω : Type*) := (ℝ≥0 × Ω) × ℝ
abbrev sigmaP (F : Filtration ℝ≥0 m) := F.predictable.prod (borel ℝ)

def tile (a b : ℝ≥0) (E : Set Ω) (J : Set ℝ) (c : ℝ) : Site Ω → ℝ :=
  ((Ioc a b ×ˢ E) ×ˢ J).indicator (fun _ => c)

inductive Positive (F : Filtration ℝ≥0 m) (T : ℝ≥0) : (Site Ω → ℝ) → Prop
  | basic {a b E J c} (ht : b ≤ T) (he : MeasurableSet[F a] E) (hj : MeasurableSet J)
      (hv : volume J ≠ ∞) (hc : 0 ≤ c) : Positive F T (tile a b E J c)
  | add {f g} (hf : Positive F T f) (hg : Positive F T g) : Positive F T (f + g)

variable {f g : Site Ω → ℝ} {s t : Set (Site Ω)}

lemma positive_zero (F : Filtration ℝ≥0 m) (T : ℝ≥0) : Positive F T 0 := by
  simpa [tile,Pi.zero_def] using (Positive.basic (F := F) (a := 0) (le_refl T)
    MeasurableSet.univ MeasurableSet.empty (by simp) (le_refl (0:ℝ)))

lemma positive_meas (hf : Positive F T f) : Measurable[sigmaP F] f := by
  induction hf with
  | basic ht he hj hv hc =>
    exact measurable_const.indicator ((measurableSet_predictable_Ioc_prod _ _ he).prod hj)
  | add _ _ ih ik => exact ih.add ik

lemma split_tile (s : Set (Site Ω))
    (hs : ∀ {a b : ℝ≥0} {E : Set Ω} {J : Set ℝ} {c : ℝ}, b ≤ T → MeasurableSet[F a] E →
      MeasurableSet J → volume J ≠ ∞ → 0 ≤ c → Positive F T (s.indicator (tile a b E J c)))
    (hf : Positive F T f) : Positive F T (s.indicator f) := by
  induction hf with
  | basic ht he hj hv hc => exact hs ht he hj hv hc
  | add _ _ ih ik =>
    rw [show ∀ u v : Site Ω → ℝ, s.indicator (u+v) = s.indicator u + s.indicator v by
      intro u v; ext z; by_cases h : z ∈ s <;> simp [h]]
    exact ih.add ik

def cuts (F : Filtration ℝ≥0 m) (T : ℝ≥0) : Set (Set (Site Ω)) :=
  {s | MeasurableSet[sigmaP F] s ∧ ∀ {f}, Positive F T f →
    Positive F T (s.indicator f) ∧ Positive F T (sᶜ.indicator f)}

lemma cut_compl (hs : s ∈ cuts F T) : sᶜ ∈ cuts F T :=
  ⟨hs.1.compl,fun {_} h => ⟨(hs.2 h).2,by rw [compl_compl]; exact (hs.2 h).1⟩⟩

lemma cut_inter (hs : s ∈ cuts F T) (ht : t ∈ cuts F T) : s ∩ t ∈ cuts F T := by
  refine ⟨hs.1.inter ht.1,fun {f} h => ⟨?_,?_⟩⟩
  · rw [← indicator_indicator]
    exact (hs.2 (ht.2 h).1).1
  rw [show (s ∩ t)ᶜ.indicator f = sᶜ.indicator f + s.indicator (tᶜ.indicator f) by
    ext z; by_cases hz : z ∈ s <;> by_cases hw : z ∈ t <;> simp [hz,hw]]
  exact (hs.2 h).2.add (hs.2 (ht.2 h).2).1

lemma cut_ring (F : Filtration ℝ≥0 m) (T : ℝ≥0) : IsSetRing (cuts F T) := by
  refine ⟨⟨@MeasurableSet.empty _ (sigmaP F),fun {_} h => by simp [h]; exact positive_zero F T⟩,?_,?_⟩
  · intro s t hs ht
    simpa using cut_compl (cut_inter (cut_compl hs) (cut_compl ht))
  intro s t hs ht
  exact cut_inter hs (cut_compl ht)

lemma cut_past (T i : ℝ≥0) {G : Set Ω} (hG : MeasurableSet[F i] G) :
    Prod.fst ⁻¹' (Ioi i ×ˢ G) ∈ cuts F T := by
  refine ⟨measurable_fst (measurableSet_predictable_Ioi_prod hG),fun {_} hf => ⟨?_,?_⟩⟩
  · refine split_tile _ ?_ hf
    intro a b E J c ht he hj hv hc
    have hm := F.mono (le_max_left a i) _ he
    have hn := F.mono (le_max_right a i) _ hG
    convert Positive.basic ht (hm.inter hn) hj hv hc using 1
    ext z
    simp only [tile,indicator,mem_preimage,mem_prod,mem_Ioi,mem_Ioc,mem_inter_iff,max_lt_iff]
    split_ifs <;> grind
  refine split_tile _ ?_ hf
  intro a b E J c ht he hj hv hc
  have hm := F.mono (le_max_left a i) _ he
  have hn := F.mono (le_max_right a i) _ hG
  convert (Positive.basic ((min_le_left b i).trans ht) he hj hv hc).add
    (Positive.basic ht (hm.diff hn) hj hv hc) using 1
  ext z
  simp only [tile,Pi.add_apply,indicator,mem_compl_iff,mem_preimage,mem_prod,mem_Ioi,mem_Ioc,
    Set.mem_sdiff,max_lt_iff,le_min_iff]
  split_ifs <;> grind

lemma cut_place (F : Filtration ℝ≥0 m) (T : ℝ≥0) (hJ : MeasurableSet J) :
    Prod.snd ⁻¹' J ∈ cuts F T := by
  have aux {K : Set ℝ} (hk : MeasurableSet K) {f : Site Ω → ℝ} (hf : Positive F T f) :
      Positive F T ((Prod.snd ⁻¹' K).indicator f) := by
    refine split_tile _ ?_ hf
    intro a b E L c ht he hj hv hc
    convert Positive.basic ht he (hk.inter hj)
      (ne_top_of_le_ne_top hv (measure_mono inter_subset_right)) hc using 1
    ext z
    simp only [tile,indicator,mem_preimage,mem_prod,mem_inter_iff]
    split_ifs <;> grind
  exact ⟨measurable_snd hJ,fun {_} hf => ⟨aux hJ hf,aux hJ.compl hf⟩⟩

lemma cut_start (T : ℝ≥0) {G : Set Ω} (hG : MeasurableSet[F ⊥] G) :
    Prod.fst ⁻¹' ({⊥} ×ˢ G) ∈ cuts F T := by
  refine ⟨measurable_fst (measurableSet_predictable_singleton_bot_prod hG),fun {_} hf => ⟨?_,?_⟩⟩
  · refine split_tile _ ?_ hf
    intro a b E J c ht he hj hv hc
    convert positive_zero F T using 1
    ext z
    have hpos : (⊥ : ℝ≥0) ≤ a := bot_le
    simp only [tile,indicator,mem_preimage,mem_prod,mem_singleton_iff,mem_Ioc,Pi.zero_apply]
    split_ifs <;> grind
  refine split_tile _ ?_ hf
  intro a b E J c ht he hj hv hc
  convert Positive.basic ht he hj hv hc using 1
  ext z
  have hpos : (⊥ : ℝ≥0) ≤ a := bot_le
  simp only [tile,indicator,mem_preimage,mem_prod,mem_singleton_iff,mem_Ioc,mem_compl_iff]
  split_ifs <;> grind

theorem cut_gen (F : Filtration ℝ≥0 m) (T : ℝ≥0) :
    sigmaP F = MeasurableSpace.generateFrom (cuts F T) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ h => h.1)
  let r := MeasurableSpace.generateFrom (cuts F T)
  change MeasurableSpace.comap Prod.fst F.predictable ⊔ MeasurableSpace.comap Prod.snd (borel ℝ) ≤ r
  apply sup_le
  · rw [MeasurableSpace.comap_le_iff_le_map]
    apply measurableSpace_le_predictable_of_measurableSet
    · exact fun _ h => MeasurableSpace.measurableSet_generateFrom (cut_start T h)
    exact fun i _ h => MeasurableSpace.measurableSet_generateFrom (cut_past T i h)
  rw [MeasurableSpace.comap_le_iff_le_map]
  exact fun _ h => MeasurableSpace.measurableSet_generateFrom (cut_place F T h)

/-- Substitution on finite partitions, retaining positive coefficients. -/
def Partitioned (F : Filtration ℝ≥0 m) (T : ℝ≥0) (f : Site Ω → ℝ) : Prop :=
  ∀ φ : ℝ → Site Ω → ℝ, (∀ c, Positive F T (φ c)) → Positive F T (fun z => φ (f z) z)

lemma partition_add (hf : Partitioned F T f) (hg : Partitioned F T g) :
    Partitioned F T (f + g) :=
  fun φ h => hf (fun x z => φ (x + g z) z) (fun x => hg (fun y => φ (x+y)) (fun _ => h _))

lemma partition_const (hs : s ∈ cuts F T) (c : ℝ) :
    Partitioned F T (s.indicator fun _ => c) := by
  intro φ h
  convert ((hs.2 (h c)).1.add (hs.2 (h 0)).2) using 1
  ext z
  by_cases hz : z ∈ s <;> simp [hz]

lemma sigma_le (F : Filtration ℝ≥0 m) : sigmaP F ≤ (inferInstance : MeasurableSpace (Site Ω)) :=
  MeasurableSpace.prod_mono (SheTheorem.predictable_le_ambient F) le_rfl

theorem partition_dense (F : Filtration ℝ≥0 m) (T : ℝ≥0)
    (ν : @Measure (Site Ω) (sigmaP F)) [@IsFiniteMeasure _ (sigmaP F) ν]
    {p : ℝ≥0∞} (hp : p ≠ ∞) (hf : @MemLp _ _ (sigmaP F) _ _ f p ν)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : Site Ω → ℝ, @eLpNorm _ _ _ _ (sigmaP F) (f-g) p ν ≤ ε ∧ Measurable[sigmaP F] g ∧ Partitioned F T g := by
  let : MeasurableSpace (Site Ω) := sigmaP F
  refine MemLp.induction_dense hp (fun g => Measurable g ∧ Partitioned F T g) ?_
    (fun _ _ h k => ⟨h.1.add k.1,partition_add h.2 k.2⟩) hf hε
  intro c s hs _ δ hd
  obtain ⟨η,hη,hh⟩ := exists_eLpNorm_indicator_le (μ := ν) hp c hd
  have hU : (univ : Set (Site Ω)) ∈ cuts F T := by
    simpa using cut_compl (cut_ring F T).empty_mem
  obtain ⟨t,ht,hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ν)
    (cut_ring F T) ⟨{univ},countable_singleton _,singleton_subset_iff.mpr hU,by simp⟩
    (cut_gen F T) hs (ENNReal.coe_pos.mpr hη)
  have htm : MeasurableSet t := ht.1
  refine ⟨_,?_,measurable_const.indicator htm,partition_const ht c⟩
  rw [eLpNorm_indicator_sub_indicator _ htm.nullMeasurableSet hs.nullMeasurableSet]
  exact hh _ hlt.le (htm.symmDiff hs).nullMeasurableSet

end Rectangle
end Unified.K1.Rect
end
end

/- 11 / Density -/
section
/-! Positive density in the mean stable clock. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace ProbabilityTheory Unified.Stable
open scoped NNReal ENNReal Topology symmDiff
namespace Unified.K1.Rect
namespace Rectangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F}
    {a b T : ℝ≥0} {J : Set ℝ}

variable {f g : Site Ω → ℝ}

def slab (Ω : Type*) (T : ℝ≥0) (J : Set ℝ) : Set (Site Ω) := (Ioc 0 T ×ˢ univ) ×ˢ J

lemma slab_meas (F : Filtration ℝ≥0 m) (T : ℝ≥0) (hJ : MeasurableSet J) :
    MeasurableSet[sigmaP F] (slab Ω T J) :=
  (measurableSet_predictable_Ioc_prod _ _ MeasurableSet.univ).prod hJ

lemma positive_clip (hg : Partitioned F T g) (hJ : MeasurableSet J) (hV : volume J ≠ ∞) :
    Positive F T ((slab Ω T J).indicator fun z => max (g z) 0) := by
  convert hg (fun c => tile 0 T univ J (max c 0))
    (fun c => Positive.basic le_rfl MeasurableSet.univ hJ hV (le_max_right c 0)) using 1
  ext z
  by_cases h : z ∈ slab Ω T J <;> simp only [slab] at h <;> simp [slab,tile,h]

lemma clip_dense (ν : Measure (Site Ω)) [IsFiniteMeasure ν] (T : ℝ≥0)
    (hJ : MeasurableSet J) (hV : volume J ≠ ∞) (hf : Measurable[sigmaP F] f)
    (hn : ∀ᵐ z ∂ν, 0 ≤ f z) (hs : ∀ᵐ z ∂ν, z ∉ slab Ω T J → f z = 0)
    {p : ℝ≥0∞} (hp : p ≠ ∞) (hi : MemLp f p ν) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ u, Positive F T u ∧ (∀ z, z ∉ slab Ω T J → u z = 0) ∧ eLpNorm (f-u) p ν ≤ ε := by
  have hft : @MemLp _ _ (sigmaP F) _ _ f p (ν.trim (sigma_le F)) := by
    rw [memLp_iff,inhmgELpNorm_trim _ hf.stronglyMeasurable]
    exact hi
  obtain ⟨g,he,hm,hg⟩ := partition_dense F T _ hp hft hε
  rw [eLpNorm_trim _ (hf.sub hm).stronglyMeasurable] at he
  have hc := positive_clip hg hJ hV
  refine ⟨_,hc,fun _ h => indicator_of_notMem h _,le_trans ?_ he⟩
  apply eLpNorm_mono_ae (((hf.sub (positive_meas hc)).mono (sigma_le F) le_rfl).aestronglyMeasurable)
  filter_upwards [hn,hs] with z hz hs'
  simp only [Pi.sub_apply,Real.norm_eq_abs]
  by_cases h : z ∈ slab Ω T J
  · rw [indicator_of_mem h]
    by_cases h' : 0 ≤ g z
    · rw [max_eq_left h']
    rw [max_eq_right (le_of_not_ge h'),sub_zero,abs_of_nonneg hz]
    exact le_trans (by linarith : f z ≤ f z - g z) (le_abs_self _)
  rw [indicator_of_notMem h,hs' h,sub_zero,abs_zero]
  exact abs_nonneg _

theorem mean_dense (ν : Measure (Site Ω)) [IsFiniteMeasure ν] (α : Index) (T : ℝ≥0)
    (hJ : MeasurableSet J) (hV : volume J ≠ ∞) (hf : Measurable[sigmaP F] f)
    (hn : ∀ᵐ z ∂ν, 0 ≤ f z) (hs : ∀ᵐ z ∂ν, z ∉ slab Ω T J → f z = 0)
    (hi : (∫⁻ z, ‖f z‖ₑ ^ α.val ∂ν) < ∞) :
    ∃ u : ℕ → Site Ω → ℝ, (∀ n, Positive F T (u n)) ∧
      (∀ n z, z ∉ slab Ω T J → u n z = 0) ∧
      Tendsto (fun n => ∫⁻ z, ‖f z - u n z‖ₑ ^ α.val ∂ν) atTop (𝓝 0) := by
  have ha := zero_lt_one.trans α.property.1
  let p := ENNReal.ofReal α.val
  have hp : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hz : p ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have he : p.toReal = α.val := ENNReal.toReal_ofReal ha.le
  have hm := (hf.mono (sigma_le F) le_rfl).aestronglyMeasurable (μ := ν)
  have hl : MemLp f p ν :=
    (memLp_iff_lintegral_rpow_eNorm_lt_top hz hp hm).mpr (by rwa [he])
  obtain ⟨d,_,dp,dz⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1 from zero_lt_one)
  choose u hu hs' he' using fun n => clip_dense ν T hJ hV hf hn hs hp hl
    (ENNReal.ofReal_pos.mpr (dp n).1).ne'
  refine ⟨u,hu,hs',?_⟩
  have ht : Tendsto (fun n => eLpNorm (f-u n) p ν) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp dz :
        Tendsto (fun n => ENNReal.ofReal (d n)) atTop (𝓝 0)) (fun _ => bot_le) he'
  have hh := ht.ennrpow_const α.val
  rw [ENNReal.zero_rpow_of_pos ha] at hh
  refine hh.congr' (.of_forall fun n => ?_)
  have hme := ((hf.sub (positive_meas (hu n))).mono (sigma_le F) le_rfl).aestronglyMeasurable (μ := ν)
  rw [eLpNorm_eq_eLpNorm' hz hp hme,he,← lintegral_rpow_eNorm_eq_rpow_eLpNorm' ha]
  rfl

abbrev clock : Measure ℝ≥0 := (volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)

theorem clock_Ioc {s t : ℝ≥0} (_hst : s ≤ t) :
    clock (Ioc s t) = ENNReal.ofReal ((t : ℝ) - s) := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hi : NNReal.toReal '' Ioc s t = Ioc (s : ℝ) (t : ℝ) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,s.val_nonneg.trans hx.1.le⟩,hx,rfl⟩
  rw [clock, he.comap_apply, hi, Real.volume_Ioc]

instance clockSigma : SigmaFinite clock :=
  SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable

lemma time_fin (a b : ℝ≥0) : clock (Ioc a b) ≠ ∞ := by
  rcases le_total a b with h|h
  · rw [clock_Ioc h]; finiteness
  · simp [Ioc_eq_empty_of_le h]

def domain (μ : Measure Ω) (T : ℝ≥0) (J : Set ℝ) : Measure (Site Ω) :=
  ((clock.restrict (Ioc 0 T)).prod μ).prod (volume.restrict J)

def energy (α : Index) (μ : Measure Ω) (T : ℝ≥0) (f : Site Ω → ℝ) :=
  ∫⁻ ω, amplitudeClock α (fun w s y => f ((s,w),y)) 0 T ω ∂μ

lemma energy_domain (μ : Measure Ω) [IsProbabilityMeasure μ] (α : Index) (T : ℝ≥0)
    (hJ : MeasurableSet J) (hf : Measurable[sigmaP F] f)
    (hs : ∀ z, z.2 ∉ J → f z = 0) :
    energy α μ T f = ∫⁻ z, ‖f z‖ₑ ^ α.val ∂domain μ T J := by
  have hm := (hf.mono (sigma_le F) le_rfl).eNorm.pow_const α.val
  let _ : IsFiniteMeasure (clock.restrict (Ioc 0 T)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (time_fin 0 T)⟩
  rw [domain,lintegral_prod _ hm.aemeasurable,
    lintegral_prod _ hm.lintegral_prod_right'.aemeasurable,
    lintegral_lintegral_swap hm.lintegral_prod_right'.aemeasurable]
  unfold energy amplitudeClock
  apply lintegral_congr
  intro ω
  apply lintegral_congr
  intro s
  rw [← lintegral_indicator hJ]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ J
  · rw [indicator_of_mem hy]
  dsimp only
  rw [indicator_of_notMem hy,hs ((s,ω),y) hy,eNorm_zero,ENNReal.zero_rpow_of_pos (zero_lt_one.trans α.property.1)]

theorem clock_dense (μ : Measure Ω) [IsProbabilityMeasure μ] (α : Index) (T : ℝ≥0)
    (hJ : MeasurableSet J) (hV : volume J ≠ ∞) (hf : Measurable[sigmaP F] f)
    (hn : ∀ᵐ z ∂domain μ T J, 0 ≤ f z) (hs : ∀ z, z.2 ∉ J → f z = 0)
    (hi : energy α μ T f < ∞) :
    ∃ u : ℕ → Site Ω → ℝ, (∀ n, Positive F T (u n)) ∧
      (∀ n z, z ∉ slab Ω T J → u n z = 0) ∧
      Tendsto (fun n => energy α μ T (f-u n)) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (clock.restrict (Ioc 0 T)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (time_fin 0 T)⟩
  let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict J) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hV⟩
  let _ : IsFiniteMeasure (domain μ T J) := by unfold domain; infer_instance
  have hm : ∀ᵐ z ∂domain μ T J, z ∉ slab Ω T J → f z = 0 := by
    unfold domain
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))] with z hz
    exact fun h => hs _ fun hy => h ⟨⟨hz,mem_univ _⟩,hy⟩
  rw [energy_domain μ α T hJ hf hs] at hi
  obtain ⟨u,hu,hb,he⟩ := mean_dense _ α T hJ hV hf hn hm hi
  refine ⟨u,hu,hb,he.congr' (.of_forall fun n => ?_)⟩
  dsimp only
  rw [energy_domain μ α T hJ (hf.sub (positive_meas (hu n))) (fun z hz => by
    rw [Pi.sub_apply,hs z hz,hb n z (fun h => hz h.2),sub_zero])]
  rfl

end Rectangle
end Unified.K1.Rect
end
end

/- Reuse / JumpStop -/
section
/- Adapted from Juan J. Jiménez, LevyIntegration/Process/{Interval,Integral,StoppedValue}.lean
   https://github.com/JuanJimenez961/levy-integration-lean/tree/c5bb211fa5742e239eef8abebff72242c91ed643
   Apache-2.0, see LICENSE-LevyIntegration.
   Modified for Unified.Stable: marked integrands, local mixed cost and UCP
   primitives. The two measures are restricted separately, including the exit atom. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.K1.Stopping
open Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {a : Index} {g : Ω × Point → ℝ}
  {σ : Ω → WithTop ℝ≥0}

omit m in
theorem jump_stop_section (M : Measure Point) (h0 : M {q : Point | q.1 = 0} = 0)
    (ω : Ω) (n : ℕ) (t : ℝ≥0) :
    (∫ q in (exhaustion a n).carrier ∩ {q : Point | q.1 ≤ t},
      clipMark n (stopped σ g (ω,q)) ∂M) =
    ∫ q in (exhaustion a n).carrier ∩
      {q : Point | q.1 ≤ (min (t : WithTop ℝ≥0) (σ ω)).untopA},
      clipMark n (g (ω,q)) ∂M := by
  let B := {q : Point | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ σ ω}
  have hL : MeasurableSet {q : Point | 0 < q.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hR : MeasurableSet {q : Point | (q.1 : WithTop ℝ≥0) ≤ σ ω} :=
    measurableSet_le (WithTop.measurable_coe.comp measurable_fst) measurable_const
  have hB : MeasurableSet B := hL.inter hR
  have he : (fun q => clipMark n (stopped σ g (ω,q))) =
      B.indicator (fun q => clipMark n (g (ω,q))) := by
    funext q
    by_cases h : q ∈ B
    · rw [indicator_of_mem h, stopped, indicator_of_mem (show (ω,q) ∈ untilSet σ from h)]
    · rw [indicator_of_notMem h, stopped, indicator_of_notMem (show (ω,q) ∉ untilSet σ from h)]
      simp [clipMark]
  rw [he,integral_indicator hB,Measure.restrict_restrict hB]
  apply setIntegral_congr_set
  rw [eventuallyEqSet_iff]
  have hn : min (t : WithTop ℝ≥0) (σ ω) ≠ ⊤ :=
    ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with q hq
  have hne : q.1 ≠ 0 := hq
  have hp : 0 < q.1 := lt_of_le_of_ne (show (0:ℝ≥0) ≤ q.1 from bot_le) hne.symm
  simp only [B, mem_inter_iff,mem_ofPred_eq,hp,true_and,
    WithTop.le_untopA_iff hn,le_min_iff,WithTop.coe_le_coe]
  tauto

theorem jump_cost_stopped (hc : LocalCost a P g) (σ : Ω → WithTop ℝ≥0) :
    LocalCost a P (stopped σ g) := by
  intro t
  filter_upwards [hc t] with ω hw
  unfold spent at *
  refine lt_of_le_of_lt (lintegral_mono ?_) hw
  intro p
  by_cases hp : (ω,p) ∈ untilSet σ <;> simp [stopped,hp]

theorem jump_cost_stopped_finite (hc : LocalCost a P g) (hf : ∀ᵐ ω ∂P, σ ω ≠ ⊤) :
    ∀ᵐ ω ∂P, (∫⁻ p, cost (stopped σ g (ω,p)) ∂intensity a) < ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => jump_cost_stopped hc σ n),hf] with ω hall hw
  obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hw
  obtain ⟨n,hn⟩ := exists_nat_gt s
  have hb : σ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := hs.ge.trans (WithTop.coe_le_coe.mpr hn.le)
  refine lt_of_eq_of_lt ?_ (hall n)
  have hm : MeasurableSet {p : Point | p.1 ≤ (n : ℝ≥0)} :=
    measurableSet_le measurable_fst measurable_const
  rw [spent,← lintegral_indicator hm]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ {q : Point | q.1 ≤ (n : ℝ≥0)}
  · rw [indicator_of_mem hp]
  · have he : (ω,p) ∉ untilSet σ := fun h => hp (WithTop.coe_le_coe.mp (h.2.trans hb))
    rw [indicator_of_notMem hp, stopped, indicator_of_notMem he, cost_zero]

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F} {I J : ℝ≥0 → Ω → ℝ}

theorem jump_ucp_stopped (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (σ : Ω → WithTop ℝ≥0) :
    IsIntegral D (fun ω p => stopped σ g (ω,p)) (stoppedProcess I σ) := by
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hi T ε hε)
    (fun _ => bot_le) ?_
  intro n
  apply measure_mono_ae
  have hm : MeasurableSet {p : Point | p.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  filter_upwards [D.N_null_of_intensity_null hm (time_fibre_null a 0)] with ω hω
  rintro ⟨t,ht,he⟩
  let r := min (t : WithTop ℝ≥0) (σ ω)
  have hn : r ≠ ⊤ := ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
  have hr : r.untopA ≤ t := (WithTop.untopA_le_iff hn).mpr (min_le_left ..)
  refine ⟨r.untopA,hr.trans ht,?_⟩
  unfold primitive at he
  rw [jump_stop_section (a := a) (σ := σ) (g := g) _ hω ω n t,
    jump_stop_section (a := a) (σ := σ) (g := g) _ (time_fibre_null a 0) ω n t] at he
  exact he

variable [F.IsComplete P] [F.IsRightContinuous]

theorem jump_compensated_stopped (hi : Compensated D g I) (hs : IsStoppingTime F σ) :
    Compensated D (stopped σ g) (stoppedProcess I σ) :=
  (jump_ucp_stopped (g := g) hi.isIntegral σ).compensated (hi.predictable.stopped hs)
    (jump_cost_stopped hi.localCost σ)

theorem jump_stopped_value (hi : Compensated D g I) (hj : Compensated D (stopped σ g) J)
    (hs : IsStoppingTime F σ) (hf : ∀ᵐ ω ∂P, σ ω ≠ ⊤) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, ∀ t : ℝ≥0, n ≤ t → J t ω = stoppedValue I σ ω := by
  filter_upwards [hj.unique (jump_compensated_stopped hi hs),hf] with ω he hw
  obtain ⟨s,hs'⟩ := WithTop.ne_top_iff_exists.mp hw
  obtain ⟨n,hn⟩ := exists_nat_gt s
  refine ⟨n,fun t ht => (he t).trans (stoppedProcess_eq_of_ge ?_)⟩
  rw [← hs']
  exact WithTop.coe_le_coe.mpr (hn.le.trans ht)

end Unified.K1.Stopping
end
end

/- 09 / Clock -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1.Poisson.HeatJump
open Stable Tail SheTheorem TopologicalSpace
variable {Ω E ι : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {α : Index} {T : ℝ≥0} {D : MarkedPRM α P F}
  {H G : ℝ≥0 → Ω → ℝ → E} {M N : ℝ≥0 → Ω → E}

def budget (P : Measure Ω) (α : Index) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) :=
  ∫⁻ ω, Tail.clock α.val 0 T H ω ∂P

def level (α : Index) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (n : ℕ) (ω : Ω) :=
  Function.hittingBtwn (fun s => Tail.clock α.val 0 s H ω) (Ici (n:ℝ≥0∞)) 0 T

def cut (τ : Ω → ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if 0 < s ∧ s ≤ τ ω then H s ω y else 0

omit m [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem increasing (α : Index) (H : ℝ≥0 → Ω → ℝ → E) (ω : Ω) :
    Monotone (fun t => Tail.clock α.val 0 t H ω) :=
  fun _ _ h => lintegral_mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr h))

omit m [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem level_le (α : Index) (H : ℝ≥0 → Ω → ℝ → E) (n : ℕ) (ω : Ω) :
    level α T H n ω ≤ T := Function.hittingBtwn_le ..

omit m [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem level_lt {s : ℝ≥0} (hs : s ≤ T) {ω : Ω} {n : ℕ} :
    level α T H n ω < s ↔ ∃ u < s, (n:ℝ≥0∞) ≤ Tail.clock α.val 0 u H ω := by
  rw [level,Function.hittingBtwn_lt_iff hs]
  simp [mem_Ico,show ∀ u : ℝ≥0, 0 ≤ u from fun _ => bot_le]

omit m [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem nested {n k : ℕ} (hn : n ≤ k) (ω : Ω) :
    level α T H n ω ≤ level α T H k ω := by
  by_contra! h
  obtain ⟨u,hu,ha⟩ := (level_lt (level_le _ _ _ _)).mp h
  exact lt_irrefl _ ((level_lt (level_le _ _ _ _)).mpr
    ⟨u,hu,(Nat.cast_le.mpr hn).trans ha⟩)

omit m [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem released {ω : Ω} (hf : Tail.clock α.val 0 T H ω ≠ ∞) :
    ∀ᶠ n in atTop, level α T H n ω = T := by
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hf
  filter_upwards [eventually_ge_atTop k] with n hn
  refine le_antisymm (level_le ..) (le_of_not_gt fun h => ?_)
  obtain ⟨u,hu,ha⟩ := (level_lt le_rfl).mp h
  exact (not_lt_of_ge ((Nat.cast_le.mpr hn).trans (ha.trans (increasing α H ω hu.le)))) hk

omit [SecondCountableTopology E] [F.IsRightContinuous] in
theorem adapted_clock (h : Pred F H) (α : Index) (t : ℝ≥0) :
    Measurable[F t] (Tail.clock α.val 0 t H) := by
  let : MeasurableSpace Ω := F t
  let c (s : ℝ) : Iic t := ⟨min s.toNNReal t,min_le_right s.toNNReal t⟩
  have hc : Measurable c := (measurable_real_toNNReal.min measurable_const).subtype_mk
  have hp : @Measurable ((Ω × ℝ) × ℝ) (ℝ≥0 × Ω) _ F.predictable
      (fun p => ((c p.1.2).val,p.1.1)) :=
    (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      ((hc.comp measurable_fst.snd).prodMk measurable_fst.fst)
  have hm : Measurable (fun p : (Ω × ℝ) × ℝ => ‖H (c p.1.2) p.1.1 p.2‖ₑ ^ α.val) :=
    (Measurable.comp h (hp.prodMk measurable_snd)).eNorm.pow_const _
  have he : Tail.clock α.val 0 t H = fun ω =>
      ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : ℝ, ‖H (c s) ω y‖ₑ ^ α.val := by
    funext ω
    simp only [Tail.clock,NNReal.coe_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp [c,min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
  rw [he]
  exact hm.lintegral_prod_right'.lintegral_prod_right'

omit [SecondCountableTopology E] in
theorem level_stop (h : Pred F H) (α : Index) (T : ℝ≥0) (n : ℕ) :
    IsStoppingTime F (fun ω => (level α T H n ω : WithTop ℝ≥0)) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  simp only [WithTop.coe_lt_coe]
  by_cases ht : t ≤ T
  · let q := denseSeq ℝ≥0
    have e : {ω | level α T H n ω < t} =
        ⋃ i : ℕ, ⋃ (_ : q i < t), {ω | (n:ℝ≥0∞) ≤ Tail.clock α.val 0 (q i) H ω} := by
      ext ω
      simp only [mem_iUnion,mem_ofPred_eq,level_lt ht]
      constructor
      · rintro ⟨s,hs,hc⟩
        have hd : Dense (range q) := denseRange_denseSeq _
        obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := hd.exists_between hs
        exact ⟨i,hj,hc.trans (increasing α H ω hi.le)⟩
      · rintro ⟨i,hi,hc⟩
        exact ⟨_,hi,hc⟩
    rw [e]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
      F.mono hi.le _ (measurableSet_le measurable_const (adapted_clock h α _))
  rw [show {ω | level α T H n ω < t} = univ from eq_univ_of_forall fun ω =>
    (level_le α H n ω).trans_lt (lt_of_not_ge ht)]
  exact MeasurableSet.univ

omit [BorelSpace E] [SecondCountableTopology E] [F.IsRightContinuous] in
theorem cut_pred (h : Pred F H) {τ : Ω → ℝ≥0}
    (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) : Pred F (cut τ H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have mτ := SheTheorem.predictable_stochasticInterval ht
  simp only [WithTop.coe_le_coe] at mτ
  exact Measurable.ite (measurable_fst (β := ℝ) mτ) h measurable_const

omit m [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem cap (α : Index) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (n : ℕ) (ω : Ω) :
    Tail.clock α.val 0 T (cut (level α T H n) H) ω ≤ n := by
  let A := fun t => Tail.clock α.val 0 t H
  have hh : level α T H n ω ≤ hit A T n ω := by
    by_contra! h
    obtain ⟨s,hs,hb⟩ := (hit_lt (level_le ..)).mp h
    exact lt_irrefl _ ((level_lt (level_le ..)).mpr ⟨s,hs,hb.le⟩)
  have bound : A (hit A T n ω) ω ≤ n := by
    exact clock_cap_of_integral (fun w s => ∫⁻ y : ℝ, ‖H s.toNNReal w y‖ₑ ^ α.val) T n ω
  refine le_trans ?_ ((increasing α H ω hh).trans bound)
  unfold Tail.clock
  simp only [NNReal.coe_zero]
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_mono
  intro s
  by_cases hs : s ∈ Ioc (0:ℝ) T
  · rw [indicator_of_mem hs]
    have hp := Real.toNNReal_pos.mpr hs.1
    by_cases hu : s.toNNReal ≤ level α T H n ω
    · rw [indicator_of_mem (show s ∈ Ioc (0:ℝ) (level α T H n ω) from
        ⟨hs.1,Real.toNNReal_le_iff_le_coe.mp hu⟩)]
      simp [cut,hp,hu]
    · simp [cut,hu,ENNReal.zero_rpow_of_pos (zero_lt_one.trans α.property.1)]
  rw [indicator_of_notMem hs]
  exact bot_le

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem budget_le (P : Measure Ω) [IsProbabilityMeasure P] (α : Index) (T : ℝ≥0)
    (H : ℝ≥0 → Ω → ℝ → E) (n : ℕ) :
    budget P α T (cut (level α T H n) H) ≤ n := by
  simpa [budget] using (lintegral_mono (μ := P) (cap α T H n))

end Unified.K1.Poisson.HeatJump
end
end

/- 09 / Helpers -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1.Poisson.HeatJump
open Stable Tail
variable {Ω E ι : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {P : Measure Ω}
  {α : Index} {T : ℝ≥0}
  {H G : ℝ≥0 → Ω → ℝ → E} {M N : ℝ≥0 → Ω → E}

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem add_pred (h : Pred F H) (g : Pred F G) : Pred F (H+G) := Measurable.add h g

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem sub_pred (h : Pred F H) (g : Pred F G) : Pred F (H-G) := Measurable.sub h g

theorem integral_form (h : Pred F H) (P : Measure Ω) (α : Index) (T : ℝ≥0) :
    budget P α T H = ∫⁻ z : Ω × ℝ × ℝ, ‖H z.2.1.toNNReal z.1 z.2.2‖ₑ ^ α.val
      ∂P.prod (Clock.spaceTime T) := by
  let _ : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  rw [lintegral_prod _ (h.meas.eNorm.pow_const α.val).aemeasurable]
  exact lintegral_congr fun ω => by simpa only [Clock.spaceTime,NNReal.coe_zero] using prod_clock h α.val 0 T ω

theorem triangle (h : Pred F H) (g : Pred F G) (P : Measure Ω) (α : Index) (T : ℝ≥0) :
    budget P α T (H+G) ≤ (2:ℝ≥0∞)^α.val * (budget P α T H + budget P α T G) := by
  rw [integral_form (add_pred h g),integral_form h,integral_form g,
    ← lintegral_add_left (h.meas.eNorm.pow_const α.val),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg
      (zero_lt_one.trans α.property.1).le (by norm_num)).ne]
  apply lintegral_mono
  intro z
  have ha := (zero_lt_one.trans α.property.1).le
  exact (ENNReal.rpow_le_rpow (eNorm_add_le _ _) ha).trans
    (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ ha)

theorem split_error (α : Index) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ d : ℝ≥0∞, 0 < d ∧ (2:ℝ≥0∞)^α.val * (d+d) < ε := by
  have h : Tendsto (fun d : ℝ≥0∞ => (2:ℝ≥0∞)^α.val * (d+d)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun d : ℝ≥0∞ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_add,mul_zero] using ENNReal.Tendsto.const_mul (ht.add ht)
      (a := (2:ℝ≥0∞)^α.val) (Or.inr (ENNReal.rpow_lt_top_of_nonneg
        (zero_lt_one.trans α.property.1).le (by norm_num)).ne)
  exact (eventually_mem_nhdsWithin.and (h.eventually (gt_mem_nhds he))).exists

def restrictY (n : ℕ) (H : ℝ≥0 → Ω → ℝ → E) (t : ℝ≥0) (ω : Ω) (y : ℝ) :=
  (Icc (-(n:ℝ)) n).indicator (H t ω) y

omit [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem restrict_pred (h : Pred F H) (n : ℕ) : Pred F (restrictY n H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.ite (measurable_snd (α := ℝ≥0 × Ω) measurableSet_Icc) h measurable_const

theorem space_tail (h : Pred F H) (hf : budget P α T H ≠ ∞) :
    Tendsto (fun n => budget P α T (H-restrictY n H)) atTop (𝓝 0) := by
  simp_rw [fun n => integral_form (sub_pred h (restrict_pred h n)) P α T]
  rw [integral_form h] at hf
  have ha := zero_lt_one.trans α.property.1
  have ht := tendsto_lintegral_filter_of_dominated_convergence (l := atTop)
    (f := fun _ => 0) _ (Eventually.of_forall fun n =>
      (sub_pred h (restrict_pred h n)).meas.eNorm.pow_const α.val)
    (Eventually.of_forall fun n => ae_of_all _ fun z => by
      by_cases hy : z.2.2 ∈ Icc (-(n:ℝ)) n <;>
        simp [restrictY,hy,ENNReal.zero_rpow_of_pos ha]) hf
    (ae_of_all _ fun z => by
      obtain ⟨k,hk⟩ := exists_nat_gt |z.2.2|
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      have hw : z.2.2 ∈ Icc (-(n:ℝ)) n := abs_le.mp (hk.le.trans (Nat.cast_le.mpr hn))
      simp [restrictY,hw,ENNReal.zero_rpow_of_pos ha])
  simpa using ht

variable (b : HilbertBasis ι ℝ E)

def proj (u : Finset ι) (H : ℝ≥0 → Ω → ℝ → E) :=
  ∑ i ∈ u, fun s ω y => component b H i s ω y • b i

omit m [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem proj_eq (u : Finset ι) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    ‖(H-proj b u H) s ω y‖ = ‖remField b u H s ω y‖ := by
  let x := H s ω y
  let l := fun i => ⟪b i,x⟫_ℝ
  let v := ∑ i ∈ u, l i • b i
  have hv : ‖v‖^2 = ∑ i ∈ u, l i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [sq] using b.orthonormal.inner_sum l l u
  have hx : ⟪x,v⟫_ℝ = ∑ i ∈ u, l i ^ 2 := by
    rw [real_inner_comm]
    simp [v,sum_inner,real_inner_smul_left,l,sq]
  simp only [proj,Pi.sub_apply,Finset.sum_apply,remField,resid,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change ‖x-v‖ = Real.sqrt (‖x‖^2 - ∑ i ∈ u, l i ^ 2)
  rw [← Real.sqrt_sq (norm_nonneg (x-v)),norm_sub_sq_real,hx,hv]
  congr 1
  ring

theorem proj_tail [IsProbabilityMeasure P] [Countable ι] (h : Pred F H) (hf : budget P α T H ≠ ∞) :
    Tendsto (fun u => budget P α T (H-proj b u H)) atTop (𝓝 0) := by
  have ha := zero_lt_one.trans α.property.1
  have he : ∀ᵐ ω ∂P, Tail.clock α.val 0 T H ω ≠ ∞ :=
    (ae_lt_top (h.clock _ _ _) hf).mono fun _ e => e.ne
  have ht := tendsto_lintegral_filter_of_dominated_convergence (l := atTop)
    (f := fun _ => 0) _ (Eventually.of_forall fun u => (rem_pred b h u).clock α.val 0 T)
    (Eventually.of_forall fun u => ae_of_all _ fun ω =>
      clock_mono ha.le (fun _ _ _ => resid_le b u _) 0 T ω) hf
    (he.mono fun _ hw => rem_clock b h ha hw)
  have eq (u : Finset ι) : budget P α T (H-proj b u H) = budget P α T (remField b u H) := by
    unfold budget Tail.clock
    exact lintegral_congr fun ω => lintegral_congr fun s => lintegral_congr fun y => by
      rw [← ofReal_norm,← ofReal_norm,proj_eq]
  simp_rw [eq]
  simpa [budget] using ht

end Unified.K1.Poisson.HeatJump
end
end

/- 11 / scalar rectangles, direct existence -/
section
noncomputable section
open Set Filter MeasureTheory TopologicalSpace ProbabilityTheory Unified.Stable
open scoped NNReal ENNReal Topology symmDiff
namespace Unified.K1.Rect
namespace Rectangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F}
    {a b T : ℝ≥0} {J : Set ℝ}

variable {f g : Site Ω → ℝ} {I U : ℝ≥0 → Ω → ℝ}

def noise (T : ℝ≥0) (f : Site Ω → ℝ) :=
  markedSlice (fun ω s y => f ((s,ω),y)) 0 T univ

lemma noise_pred (T : ℝ≥0) (hf : Measurable[sigmaP F] f) :
    MarkedPredictable F (noise T f) :=
  markedSlice_pred (H := fun ω s y => f ((s,ω),y)) hf MeasurableSet.univ 0 T
def region (a b : ℝ≥0) (J K : Set ℝ) := Ioc a b ×ˢ J ×ˢ K
def integrand (a b : ℝ≥0) (J K : Set ℝ) (w : Ω × Point) :=
  (region a b J K).indicator (fun p => max p.2.2 0) w.2

variable [F.IsComplete μ] [F.IsRightContinuous]
lemma mask_rectangle {E : Set Ω} (he : MeasurableSet[F a] E) {I : ℝ≥0 → Ω → ℝ}
    (hi : Compensated N (integrand a b J univ) I) :
    Compensated N ((E ×ˢ univ).indicator (integrand a b J univ)) (fun t => E.indicator (I t)) := by
  have hp := hi.predictable.futureSet he
  have heq : (futureSet a E).indicator (integrand a b J univ) =
      (E ×ˢ univ).indicator (integrand a b J univ) := by
    ext z
    by_cases h : a < z.2.1
    · by_cases hw : z.1 ∈ E <;> simp [futureSet,hw,h]
    have hh : z.2 ∉ region a b J univ := fun hm => h hm.1.1
    by_cases hw : z.1 ∈ E <;> simp [futureSet,hw,h,integrand,hh]
  rw [heq] at hp
  apply (hi.isIntegral.mask E).compensated hp
  intro t
  filter_upwards [hi.localCost t] with ω hw
  refine lt_of_le_of_lt (lintegral_mono fun p => ?_) hw
  by_cases h : ω ∈ E <;> simp [h]

lemma tile_integral {E : Set Ω} {c : ℝ} (ht : b ≤ T) (he : MeasurableSet[F a] E)
    (hj : MeasurableSet J) (hv : volume J ≠ ∞) (hc : 0 ≤ c) {I : ℝ≥0 → Ω → ℝ}
    (hi : Compensated N (integrand a b J univ) I) :
    Compensated N (noise T (tile a b E J c)) (fun t ω => c * E.indicator (I t) ω) := by
  apply ((mask_rectangle he hi).mul c).congr_field
    (noise_pred T (positive_meas (Positive.basic ht he hj hv hc)))
  have hz : ∀ᵐ p ∂intensity α, 0 < p.2.2 := by
    have h0 : intensity α (univ ×ˢ univ ×ˢ Iic 0) = 0 := by
      rw [intensity_rectangle,marks_nonpositive,mul_zero,mul_zero]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with p h
    exact lt_of_not_ge fun hn => h ⟨mem_univ _,mem_univ _,hn⟩
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hz] with z h
  have hm : 0 < z.2.2.2 := h
  simp only [noise,markedSlice,tile,integrand,region,indicator,mem_prod,mem_univ,
    mem_inter_iff,mem_preimage,mem_Ioc,max_eq_left hm.le]
  have ha : 0 ≤ a := bot_le
  split_ifs <;> grind

omit m in
lemma noise_add (T : ℝ≥0) (f g : Site Ω → ℝ) :
    noise T (f+g) = noise T f + noise T g := by
  funext z
  by_cases h : z.2.1 ∈ Ioc 0 T <;> simp [noise,markedSlice,h,add_mul]

theorem noise_exists (N : MarkedPRM α μ F) (hf : Measurable[sigmaP F] f)
    (he : energy α μ T f < ∞) :
    ∃ I, Compensated N (noise T f) I ∧ Adapted F I ∧ Measurable (Function.uncurry I) ∧
      ∀ ω, IsCadlag (fun t => I t ω) := by
  let H := fun s ω y => f ((s,ω),y)
  have hp : Tail.Pred F H := hf
  refine N.exists_slice (H := fun ω s y => H s ω y) hp MeasurableSet.univ ?_
  simp_rw [amplitudeClock_eq]
  apply ae_lt_top' (hp.clock α.val 0 T).aemeasurable
  unfold energy at he
  simpa only [← amplitudeClock_eq] using he.ne

/-- Unit deterministic rectangle. Only the measure of the space interval
and the finite time horizon enter the integrability check. -/
theorem exists_integral (N : MarkedPRM α μ F) (a b : ℝ≥0) (hJ : MeasurableSet J)
    (hV : volume J ≠ ∞) : ∃ I, Compensated N (integrand a b J univ) I := by
  let g := tile a b (univ : Set Ω) J 1
  have hg : Measurable[sigmaP F] g :=
    positive_meas (.basic (le_refl b) MeasurableSet.univ hJ hV zero_le_one)
  have gs : ∀ z, z.2 ∉ J → g z = 0 := by
    intro z hz
    simp [g,tile,hz]
  have he : energy α μ b g < ∞ := by
    rw [energy_domain μ α b hJ hg gs]
    let _ : IsFiniteMeasure (clock.restrict (Ioc 0 b)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (time_fin 0 b)⟩
    let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict J) := ⟨by
      rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hV⟩
    let _ : IsFiniteMeasure (domain μ b J) := by unfold domain; infer_instance
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => (1:ℝ≥0∞)) fun z => ?_) (by simp)
    have ha := zero_lt_one.trans α.property.1
    simp only [g,tile,indicator]
    split <;> simp [ENNReal.zero_rpow_of_pos ha]
  obtain ⟨I,hi,_⟩ := noise_exists N hg he
  refine ⟨I,?_⟩
  have eq : noise b g = integrand (Ω := Ω) a b J univ := by
    funext z
    simp only [g,noise,markedSlice,tile,integrand,region,indicator,mem_prod,mem_univ,
      mem_inter_iff,mem_preimage,mem_Ioc]
    have ha : 0 ≤ a := bot_le
    split_ifs <;> simp_all only [one_mul,zero_mul] <;> grind
  rwa [eq] at hi

theorem step_identification (N : MarkedPRM α μ F) {f : Site Ω → ℝ} (hf : Positive F T f) :
    ∃ I, Compensated N (noise T f) I := by
  induction hf with
  | @basic a b A J c ht he hj hv hc =>
    obtain ⟨I,hi⟩ := exists_integral N a b hj hv
    exact ⟨_,tile_integral ht he hj hv hc hi⟩
  | add _ _ p q =>
    obtain ⟨I,hi⟩ := p
    obtain ⟨K,hk⟩ := q
    rw [noise_add]
    exact ⟨_,hi.add hk⟩
end Rectangle
end Unified.K1.Rect
end
end

/- 09 / rectangle sums -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1.Poisson.HeatJump
open Stable Tail
variable {Ω E ι : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {α : Index} {T : ℝ≥0} {D : MarkedPRM α P F}
  {H G : ℝ≥0 → Ω → ℝ → E} {M N : ℝ≥0 → Ω → E}

open K1.Rect.Rectangle

def line (f : Site Ω → ℝ) (x : E) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  f ((s,ω),y) • x

inductive Form (F : Filtration ℝ≥0 m) (T : ℝ≥0) : (ℝ≥0 → Ω → ℝ → E) → Prop
  | atom {f : Site Ω → ℝ} (x : E) (hf : Positive F T f) : Form F T (line f x)
  | add {f g} (hf : Form F T f) (hg : Form F T g) : Form F T (f+g)

/-- An explicit sum on the original driver, before any choice of a càdlàg version. -/
inductive Rectangles (D : MarkedPRM α P F) (T : ℝ≥0) :
    (Site Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → Prop
  | basic {a b E J c} (ht : b ≤ T) (he : MeasurableSet[F a] E) (hj : MeasurableSet J)
      (hv : volume J ≠ ∞) (hc : 0 ≤ c) {I : ℝ≥0 → Ω → ℝ}
      (hi : Compensated D (K1.Rect.Rectangle.integrand a b J univ) I) :
      Rectangles D T (tile a b E J c) (fun t ω => c * E.indicator (I t) ω)
  | add {f g U V} (hu : Rectangles D T f U) (hv : Rectangles D T g V) :
      Rectangles D T (f+g) (U+V)

theorem rectangle_expansion {f : Site Ω → ℝ} (hf : Positive F T f) {I : ℝ≥0 → Ω → ℝ}
    (hi : Compensated D (noise T f) I) :
    ∃ U, Rectangles D T f U ∧ ∀ᵐ ω ∂P, ∀ t, I t ω = U t ω := by
  suffices ∃ U, Rectangles D T f U ∧ Compensated D (noise T f) U by
    obtain ⟨U,hu,h⟩ := this
    exact ⟨U,hu,hi.unique h⟩
  clear hi
  induction hf with
  | @basic a b A J c ht he hj hv hc =>
    obtain ⟨K,hk⟩ := exists_integral D a b hj hv
    exact ⟨_,.basic ht he hj hv hc hk,tile_integral ht he hj hv hc hk⟩
  | add _ _ a c =>
    obtain ⟨K,hk,h1⟩ := a
    obtain ⟨L,hl,h2⟩ := c
    rw [noise_add]
    exact ⟨_,.add hk hl,h1.add h2⟩

inductive SumOn (D : MarkedPRM α P F) (T : ℝ≥0) :
    (ℝ≥0 → Ω → ℝ → E) → (ℝ≥0 → Ω → E) → Prop
  | atom {f : Site Ω → ℝ} (x : E) (hf : Positive F T f) {I : ℝ≥0 → Ω → ℝ}
      (hi : Compensated D (noise T f) I)
      (hu : ∃ U, Rectangles D T f U ∧ ∀ᵐ ω ∂P, ∀ t, I t ω = U t ω)
      (ha : Adapted F I) (hc : ∀ ω, IsCadlag (fun t => I t ω)) :
      SumOn D T (line f x) (fun t ω => I t ω • x)
  | add {f g U V} (hu : SumOn D T f U) (hv : SumOn D T g V) : SumOn D T (f+g) (U+V)

omit [F.IsRightContinuous] in
theorem simple_pred (h : Form F T H) : Pred F H := by
  induction h with
  | atom x hf =>
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact (positive_meas hf).smul measurable_const
  | add _ _ a c => exact Measurable.add a c

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem simple_sum (D : MarkedPRM α P F) (h : Form F T H) :
    ∃ M, SumOn D T H M := by
  induction h with
  | @atom f x hf =>
    obtain ⟨I,hi⟩ := step_identification D hf
    obtain ⟨J,hj,ha,_,hc⟩ := (D.exists_compensated_iff hi.predictable).mpr hi.localCost
    exact ⟨_,.atom x hf hj (rectangle_expansion hf hj) ha hc⟩
  | add _ _ a c =>
    obtain ⟨I,hi⟩ := a
    obtain ⟨J,hj⟩ := c
    exact ⟨_,.add hi hj⟩

variable {b : HilbertBasis ι ℝ E}

theorem simple_jump (b : HilbertBasis ι ℝ E) (h : SumOn D T H M) :
    Form F T H ∧ Jump b D H 0 T univ M := by
  induction h with
  | @atom f x hf I hi hu ha hc =>
    refine ⟨.atom x hf,fun t => (ha t).smul measurable_const,
      fun ω => (hc ω).continuous_comp (show Continuous (fun c : ℝ => c • x) by fun_prop),?_⟩
    intro i
    have a := hi.mul ⟪b i,x⟫_ℝ
    have e : markedSlice (fun ω s y => component b (line f x) i s ω y) 0 T univ =
        fun z => ⟪b i,x⟫_ℝ * noise T f z := by
      funext z
      by_cases hz : z.2.1 ∈ Ioc 0 T <;>
        simp [component,line,markedSlice,noise,hz,inner_smul_right]
      ring
    rw [e]
    simpa only [inner_smul_right,mul_comm] using a
  | @add f g U V _ _ a c =>
    refine ⟨.add a.1 c.1,fun t => (a.2.1 t).add (c.2.1 t),
      fun ω => (a.2.2.1 ω).add (c.2.2.1 ω),?_⟩
    intro i
    have z := (a.2.2.2 i).add (c.2.2.2 i)
    have e : markedSlice (fun ω s y => component b (f+g) i s ω y) 0 T univ =
        markedSlice (fun ω s y => component b f i s ω y) 0 T univ +
        markedSlice (fun ω s y => component b g i s ω y) 0 T univ := by
      funext z
      by_cases hz : z.2.1 ∈ Ioc 0 T <;>
        simp [component,markedSlice,hz,inner_add_right,add_mul]
    rw [e]
    simp only [Pi.add_apply,inner_add_right]
    exact z

theorem jump_difference (a : Jump b D H 0 T univ M) (c : Jump b D G 0 T univ N) :
    Jump b D (H-G) 0 T univ (M-N) := by
  refine ⟨fun t => (a.1 t).sub (c.1 t),fun ω => (a.2.1 ω).sub (c.2.1 ω),?_⟩
  intro i
  have e : markedSlice (fun ω s y => component b (H-G) i s ω y) 0 T univ =
      markedSlice (fun ω s y => component b H i s ω y) 0 T univ -
      markedSlice (fun ω s y => component b G i s ω y) 0 T univ := by
    funext z
    by_cases hz : z.2.1 ∈ Ioc 0 T <;>
      simp [component,markedSlice,hz,inner_sub_right,sub_mul]
  rw [e]
  simp only [Pi.sub_apply,inner_sub_right]
  exact (a.2.2 i).sub (c.2.2 i)

end Unified.K1.Poisson.HeatJump
end
end

/- 09 / Dense -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1.Poisson.HeatJump
open Stable Tail
variable {Ω E ι : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {α : Index} {T : ℝ≥0} {D : MarkedPRM α P F}
  {H G : ℝ≥0 → Ω → ℝ → E} {M N : ℝ≥0 → Ω → E}

open K1.Rect.Rectangle

def Near (P : Measure Ω) (F : Filtration ℝ≥0 m) (α : Index) (T : ℝ≥0)
    (H : ℝ≥0 → Ω → ℝ → E) : Prop :=
  Pred F H ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ G, Form F T G ∧ budget P α T (H-G) < ε

omit [IsProbabilityMeasure P] in
theorem plus_near (a : Near P F α T H) (c : Near P F α T G) :
    Near P F α T (H+G) := by
  refine ⟨add_pred a.1 c.1,fun ε he => ?_⟩
  obtain ⟨d,hd,hs⟩ := split_error α he
  obtain ⟨U,hu,h1⟩ := a.2 d hd
  obtain ⟨V,hv,h2⟩ := c.2 d hd
  refine ⟨_,.add hu hv,?_⟩
  rw [add_sub_add_comm]
  exact lt_of_le_of_lt (triangle (sub_pred a.1 (simple_pred hu)) (sub_pred c.1 (simple_pred hv))
    P α T) (lt_of_le_of_lt (mul_le_mul_right (add_le_add h1.le h2.le) _) hs)

omit [IsProbabilityMeasure P] in
theorem limit_near {κ : Type*} {l : Filter κ} [NeBot l]
    {U : κ → ℝ≥0 → Ω → ℝ → E} (h : Pred F H) (a : ∀ n, Near P F α T (U n))
    (lim : Tendsto (fun n => budget P α T (H-U n)) l (𝓝 0)) : Near P F α T H := by
  refine ⟨h,fun ε he => ?_⟩
  obtain ⟨d,hd,hs⟩ := split_error α he
  obtain ⟨i,hi⟩ := (lim.eventually (gt_mem_nhds hd)).exists
  obtain ⟨V,hv,hv'⟩ := (a i).2 d hd
  refine ⟨V,hv,?_⟩
  rw [← sub_add_sub_cancel H (U i) V]
  exact lt_of_le_of_lt (triangle (sub_pred h (a i).1) (sub_pred (a i).1 (simple_pred hv))
    P α T) (lt_of_le_of_lt (mul_le_mul_right (add_le_add hi.le hv'.le) _) hs)

omit [CompleteSpace E] in
theorem zero_near (P : Measure Ω) (F : Filtration ℝ≥0 m) (α : Index) (T : ℝ≥0) :
    Near P F α T (0 : ℝ≥0 → Ω → ℝ → E) := by
  have hz : Form F T (0 : ℝ≥0 → Ω → ℝ → E) := by
    have p : Positive F T (tile 0 T univ ∅ 0) :=
      .basic le_rfl MeasurableSet.univ MeasurableSet.empty (by simp) le_rfl
    simpa [show line (tile (Ω := Ω) 0 T univ ∅ 0) (0:E) = 0 from by
      funext s ω y; simp [line]] using Form.atom (0:E) p
  refine ⟨simple_pred hz,fun ε he => ⟨_,hz,?_⟩⟩
  simpa [budget,Tail.clock,ENNReal.zero_rpow_of_pos (zero_lt_one.trans α.property.1)] using he

theorem scalar_energy (f : Site Ω → ℝ) (P : Measure Ω) (α : Index) (T : ℝ≥0) :
    K1.Rect.Rectangle.energy α P T f = budget P α T (fun s ω y => f ((s,ω),y)) := by
  unfold K1.Rect.Rectangle.energy budget
  exact lintegral_congr fun ω => amplitudeClock_eq α (fun s w y => f ((s,w),y)) 0 T ω

omit [CompleteSpace E] in
theorem positive_near {f : Site Ω → ℝ} (x : E) (hx : ‖x‖ = 1)
    (hf : Measurable[sigmaP F] f) (hn : ∀ z, 0 ≤ f z) (he : K1.Rect.Rectangle.energy α P T f ≠ ∞)
    {J : Set ℝ} (hj : MeasurableSet J) (hv : volume J ≠ ∞)
    (hs : ∀ z, z.2 ∉ J → f z = 0) : Near P F α T (line f x) := by
  obtain ⟨g,hg,_,lim⟩ := clock_dense P α T hj hv hf (ae_of_all _ hn) hs (lt_top_iff_ne_top.mpr he)
  refine ⟨?_,fun ε e => ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact hf.smul measurable_const
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds e)).exists
  refine ⟨_,.atom x (hg k),?_⟩
  rw [scalar_energy] at hk
  simpa only [budget,Tail.clock,line,Pi.sub_apply,← sub_smul,← ofReal_norm,
    norm_smul,hx,mul_one] using hk

theorem scalar_near {f : Site Ω → ℝ} (x : E) (hx : ‖x‖ = 1)
    (hf : Measurable[sigmaP F] f) (he : K1.Rect.Rectangle.energy α P T f ≠ ∞)
    {J : Set ℝ} (hj : MeasurableSet J) (hv : volume J ≠ ∞)
    (hs : ∀ z, z.2 ∉ J → f z = 0) : Near P F α T (line f x) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have aux (g : Site Ω → ℝ) (le : ∀ z, ‖g z‖ ≤ ‖f z‖) : K1.Rect.Rectangle.energy α P T g ≠ ∞ := by
    rw [scalar_energy] at he ⊢
    exact ne_top_of_le_ne_top he (lintegral_mono (clock_mono (zero_lt_one.trans α.property.1).le
      (fun s ω y => le ((s,ω),y)) 0 T))
  let u := fun z => max (f z) 0
  let v := fun z => max (-f z) 0
  have a : Near P F α T (line u x) := positive_near x hx (hf.max measurable_const)
    (fun _ => le_max_right ..) (aux u fun z => by
      simp only [u,Real.norm_eq_abs,abs_of_nonneg (le_max_right (f z) 0)]
      exact max_le (le_abs_self _) (abs_nonneg _)) hj hv (fun z hz => by simp [u,hs z hz])
  have c : Near P F α T (line v (-x)) := positive_near (-x) (by simpa using hx)
    (hf.neg.max measurable_const) (fun _ => le_max_right ..) (aux v fun z => by
      simp only [v,Real.norm_eq_abs,abs_of_nonneg (le_max_right (-f z) 0)]
      exact max_le (neg_le_abs _) (abs_nonneg _)) hj hv (fun z hz => by simp [v,hs z hz])
  have eq : line u x + line v (-x) = line f x := by
    funext s ω y
    simp only [line,Pi.add_apply,smul_neg,← sub_eq_add_neg,← sub_smul]
    congr 1
    unfold u v
    grind
  rw [← eq]
  exact plus_near a c



theorem vector_near [Countable ι] (b : HilbertBasis ι ℝ E)
    (h : Pred F H) (hf : budget P α T H ≠ ∞) : Near P F α T H := by
  apply limit_near h _ (space_tail h hf)
  intro n
  have hh := restrict_pred h n
  have ha := zero_lt_one.trans α.property.1
  have he : budget P α T (restrictY n H) ≠ ∞ := by
    refine ne_top_of_le_ne_top hf (lintegral_mono (clock_mono ha.le ?_ 0 T))
    intro s ω y
    by_cases hy : y ∈ Icc (-(n:ℝ)) n <;> simp [restrictY,hy]
  apply limit_near hh _ (proj_tail b hh he)
  intro u
  classical
  induction u using Finset.induction_on with
  | empty => simpa [proj] using (zero_near (E := E) P F α T)
  | @insert i u hi ih =>
    rw [proj,Finset.sum_insert hi]
    apply plus_near _ ih
    let f := fun z : Site Ω => component b (restrictY n H) i z.1.1 z.1.2 z.2
    have ef : K1.Rect.Rectangle.energy α P T f ≠ ∞ := by
      rw [scalar_energy]
      exact ne_top_of_le_ne_top he (lintegral_mono (clock_mono ha.le (component_le b i) 0 T))
    apply scalar_near (b i) (b.orthonormal.norm_eq_one i) (component_pred b hh i) ef
      (measurableSet_Icc (a := -(n:ℝ)) (b := (n:ℝ))) (isCompact_Icc.measure_lt_top.ne)
    intro z hz
    simp [component,restrictY,hz]

end Unified.K1.Poisson.HeatJump
end
end

/- 09 / Process -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1.Poisson.HeatJump
open Stable Tail
variable {Ω E ι : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {α : Index} {T : ℝ≥0} {D : MarkedPRM α P F}
  {H G : ℝ≥0 → Ω → ℝ → E} {M N : ℝ≥0 → Ω → E}

def halted (τ : Ω → ℝ≥0) (M : ℝ≥0 → Ω → E) (s : ℝ≥0) (ω : Ω) :=
  M (min (τ ω) s) ω

def Ucp (P : Measure Ω) (T : ℝ≥0) (V : ℕ → ℝ≥0 → Ω → E) (M : ℝ≥0 → Ω → E) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ∃ t ≤ T, ε < ‖V n t ω - M t ω‖}) atTop (𝓝 0)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] in
theorem subsequence {V : ℕ → ℝ≥0 → Ω → E} (h : Ucp P T V M) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ ω ∂P, ∀ t ≤ T,
      Tendsto (fun n => V (j n) t ω) atTop (𝓝 (M t ω)) := by
  obtain ⟨j,hj,he⟩ := outer_diagonal (P := P)
    (B := fun k n => {ω | ∃ t ≤ T, (1/2:ℝ)^k < ‖V n t ω - M t ω‖})
    (fun _ => h _ (by positivity))
  refine ⟨j,hj,he.mono fun ω hw t ht => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  filter_upwards [hw] with n hn
  rw [dist_eq_norm]
  exact le_of_not_gt fun e => hn ⟨t,ht,e⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] in
theorem unique_limit {V : ℕ → ℝ≥0 → Ω → E} (h : Ucp P T V M) (g : Ucp P T V N) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, M t ω = N t ω := by
  obtain ⟨j,hj,he⟩ := subsequence h
  have k : Ucp P T (V ∘ j) N := fun ε e => (g ε e).comp hj.tendsto_atTop
  obtain ⟨l,hl,hl'⟩ := subsequence k
  filter_upwards [he,hl'] with ω a c t ht
  exact tendsto_nhds_unique ((a t ht).comp hl.tendsto_atTop) (c t ht)

variable [InnerProductSpace ℝ E] [CompleteSpace E] {b : HilbertBasis ι ℝ E}

variable [Countable ι]

theorem stopped_jump (j : Jump b D H 0 T univ M) (h : Pred F H)
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 T H ω ≠ ∞) (n : ℕ) :
    Jump b D (cut (level α T H n) H) 0 T univ (halted (level α T H n) M) := by
  let τ := level α T H n
  have ht := level_stop h α T n
  have coord (i : ι) : Compensated D
      (markedSlice (fun ω s y => component b (cut τ H) i s ω y) 0 T univ)
      (fun t ω => ⟪b i,halted τ M t ω⟫_ℝ) := by
    have hi := K1.Stopping.jump_compensated_stopped
      (j.scalarize h MeasurableSet.univ hf (b i)) ht
    have e : markedSlice (fun ω s y => component b (cut τ H) i s ω y) 0 T univ =
        Stable.stopped (fun ω => (τ ω : WithTop ℝ≥0))
          (markedSlice (fun ω s y => ⟪b i,H s ω y⟫_ℝ) 0 T univ) := by
      funext z
      simp only [markedSlice,Stable.stopped,untilSet,component,cut,indicator,mem_inter_iff,
        mem_univ,mem_preimage,mem_Ioc,mem_ofPred_eq,WithTop.coe_le_coe]
      split_ifs <;> simp
    rw [e]
    convert hi using 1
    funext t ω
    simp only [halted,τ,stoppedProcess,← WithTop.coe_min,min_comm]
    rfl
  obtain ⟨Y,hy⟩ := jump_exists b D (cut_pred h ht) MeasurableSet.univ
    (ae_of_all _ fun ω => ne_top_of_le_ne_top (by finiteness) (cap α T H n ω))
  have eq : ∀ᵐ ω ∂P, ∀ t, halted τ M t ω = Y t ω := by
    filter_upwards [ae_all_iff.mpr fun i => (coord i).unique (hy.2.2 i)] with ω hw t
    apply b.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
    exact hw i t
  refine ⟨?_,fun ω => cadlag_min (j.2.1 ω) (τ ω),coord⟩
  intro t A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hy.1 t hA)
  filter_upwards [eq] with ω hw
  exact iff_of_eq (congrArg (fun x => x ∈ A) (hw t))

theorem process_bound (j : Jump b D H 0 T univ M) (h : Pred F H)
    {ε : ℝ} (he : 0 < ε) :
    P {ω | ∃ t ≤ T, ε < ‖M t ω‖} ≤ finiteConstant α *
      (budget P α T H * (ENNReal.ofReal (ε^α.val))⁻¹) := by
  have a := j.local_tail h MeasurableSet.univ (r := 0) (G := univ) MeasurableSet.univ he
  rw [univ_inter,Measure.restrict_univ] at a
  refine le_trans (measure_mono_ae ?_) (a.trans (mul_le_mul_right ?_ _))
  · filter_upwards [maximum_eq j.zero T] with ω hw
    rintro ⟨t,ht,he'⟩
    rw [hw]
    exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff_of_nonneg he.le |>.mpr he')
      (le_iSup₂_of_le t ht (by rw [size,ofReal_norm]))
  · have ne := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos he α.val)).ne'
    rw [budget,← lintegral_mul_const' _ _ ne]
    exact lintegral_mono fun ω => (min_le_right ..).trans_eq (div_eq_mul_inv ..)

theorem varying {K U : ℕ → ℝ≥0 → Ω → ℝ → E} {V W : ℕ → ℝ≥0 → Ω → E}
    (a : ∀ n, Jump b D (K n) 0 T univ (V n)) (c : ∀ n, Jump b D (U n) 0 T univ (W n))
    (p : ∀ n, Pred F (K n)) (q : ∀ n, Pred F (U n))
    (err : Tendsto (fun n => budget P α T (K n - U n)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P {ω | ∃ t ≤ T, ε < ‖V n t ω - W n t ω‖}) atTop (𝓝 0) := by
  have ne := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos he α.val)).ne'
  have h := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const err (Or.inr ne))
    (Or.inr (finiteConstant_lt_top α).ne)
  rw [zero_mul,mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun n => process_bound (jump_difference (a n) (c n)) (Measurable.sub (p n) (q n)) he)

end Unified.K1.Poisson.HeatJump
end
end

/- 09 / resolution -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1.Poisson.HeatJump
open Stable Tail
variable {Ω E ι : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {α : Index} {T : ℝ≥0} {D : MarkedPRM α P F}
  {H G : ℝ≥0 → Ω → ℝ → E} {M N : ℝ≥0 → Ω → E}

variable [InnerProductSpace ℝ E] [CompleteSpace E] {b : HilbertBasis ι ℝ E}

variable [Countable ι]

/-- The fields and their original-driver sums are paired, with no moment imposed on M. -/
def Approx (D : MarkedPRM α P F) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E)
    (K : ℕ → ℝ≥0 → Ω → ℝ → E) (V : ℕ → ℝ≥0 → Ω → E) : Prop :=
  (∀ n, SumOn D T (K n) (V n)) ∧ Tendsto (fun n => budget P α T (H-K n)) atTop (𝓝 0)

theorem approx_exists (D : MarkedPRM α P F) (b : HilbertBasis ι ℝ E)
    (h : Pred F H) (hf : budget P α T H ≠ ∞) : ∃ K V, Approx D T H K V := by
  obtain ⟨e,_,ep,el⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ≥0∞) < 1 from zero_lt_one)
  choose K hk he using fun n => (vector_near b h hf).2 _ (ep n).1
  choose V hv using fun n => simple_sum D (hk n)
  exact ⟨K,V,hv,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds el
    (fun _ => bot_le) (fun n => (he n).le)⟩

theorem any_approx (j : Jump b D H 0 T univ M) (h : Pred F H)
    {K : ℕ → ℝ≥0 → Ω → ℝ → E} {V : ℕ → ℝ≥0 → Ω → E} (a : Approx D T H K V) :
    Ucp P T V M ∧ ∀ N, Ucp P T V N → ∀ᵐ ω ∂P, ∀ t ≤ T, N t ω = M t ω := by
  have hp (n : ℕ) := simple_jump b (a.1 n)
  have lim : Ucp P T V M := by
    intro ε he
    have e := varying (fun _ => j) (fun n => (hp n).2) (fun _ => h)
      (fun n => simple_pred (hp n).1) a.2 he
    refine e.congr' (Eventually.of_forall fun n => ?_)
    congr 1
    ext ω
    exact exists_congr fun t => by rw [norm_sub_rev]
  exact ⟨lim,fun _ u => unique_limit u lim⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem early_small (h : Pred F H)
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 T H ω ≠ ∞) :
    Tendsto (fun n : ℕ => P {ω | (n:ℝ≥0∞) ≤ Tail.clock α.val 0 T H ω}) atTop (𝓝 0) := by
  let A := fun n : ℕ => {ω | (n:ℝ≥0∞) ≤ Tail.clock α.val 0 T H ω}
  have ha : Antitone A := fun i j e _ hw => (show (i:ℝ≥0∞) ≤ j from Nat.cast_le.mpr e).trans hw
  have hs : P (⋂ n, A n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hf] with ω hw
    obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hw
    exact fun he => hk.not_ge (mem_iInter.mp he k)
  have hl := tendsto_measure_iInter_atTop (μ := P) (s := A)
    (fun _ => (measurableSet_le measurable_const (h.clock _ _ _)).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [hs] at hl
  exact hl

theorem remove_levels (j : Jump b D H 0 T univ M) (h : Pred F H)
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 T H ω ≠ ∞)
    {K : ℕ → ℝ≥0 → Ω → ℝ → E} {V : ℕ → ℝ≥0 → Ω → E}
    (a : ∀ n, SumOn D T (K n) (V n))
    (lim : Tendsto (fun n => budget P α T (cut (level α T H n) H-K n)) atTop (𝓝 0)) :
    Ucp P T V M := by
  intro ε he
  have hp (n : ℕ) := simple_jump b (a n)
  have u := varying (stopped_jump j h hf) (fun n => (hp n).2)
    (fun n => cut_pred h (level_stop h α T n)) (fun n => simple_pred (hp n).1) lim he
  have l := (early_small h hf).add u
  rw [zero_add] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
    (fun _ => bot_le) (fun n => le_trans (measure_mono ?_) (measure_union_le _ _))
  rintro ω ⟨t,ht,hε⟩
  by_cases le : t ≤ level α T H n ω
  · right
    refine ⟨t,ht,?_⟩
    rw [halted,min_eq_right le,norm_sub_rev]
    exact hε
  obtain ⟨s,hs,hs'⟩ := (level_lt ht).mp (lt_of_not_ge le)
  exact Or.inl (hs'.trans (increasing α H ω (hs.le.trans ht)))

/-- The level is the first time the cumulative clock reaches n, capped at T.
The final sequence need only approximate the corresponding stopped fields in mean
clock. No integrability in expectation of the unstopped clock is used. -/
structure Resolution (b : HilbertBasis ι ℝ E) (D : MarkedPRM α P F)
    (H : ℝ≥0 → Ω → ℝ → E) (T : ℝ≥0) (M : ℝ≥0 → Ω → E) : Prop where
  original : Jump b D H 0 T univ M
  stop : ∀ n, IsStoppingTime F (fun ω => (level α T H n ω : WithTop ℝ≥0))
  bounded : ∀ n, budget P α T (cut (level α T H n) H) ≤ n
  stopped : ∀ n, Jump b D (cut (level α T H n) H) 0 T univ (halted (level α T H n) M)
  consistent : ∀ n Y, Jump b D (cut (level α T H n) H) 0 T univ Y →
    ∀ᵐ ω ∂P, ∀ t, Y t ω = M (min (level α T H n ω) t) ω
  overlap : ∀ᵐ ω ∂P, (∀ᶠ n in atTop, level α T H n ω = T) ∧
    ∀ n k : ℕ, n ≤ k → ∀ t ≤ level α T H n ω,
      halted (level α T H k) M t ω = halted (level α T H n) M t ω
  layers : ∀ n, ∃ K V, Approx D T (cut (level α T H n) H) K V
  canonical : ∀ n K V, Approx D T (cut (level α T H n) H) K V →
    Ucp P T V (halted (level α T H n) M) ∧
    ∀ N, Ucp P T V N → ∀ᵐ ω ∂P, ∀ t ≤ T, N t ω = halted (level α T H n) M t ω
  unstopped : ∃ (K : ℕ → ℝ≥0 → Ω → ℝ → E) (V : ℕ → ℝ≥0 → Ω → E),
    (∀ n, SumOn D T (K n) (V n)) ∧
    Tendsto (fun n => budget P α T (cut (level α T H n) H-K n)) atTop (𝓝 0) ∧ Ucp P T V M

end Unified.K1.Poisson.HeatJump

namespace Unified.K1.Rect
open K1.Poisson.HeatJump Tail Stable
variable {Ω E ι : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [Countable ι] {b : HilbertBasis ι ℝ E}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {α : Index} {T : ℝ≥0} {D : MarkedPRM α P F}
  {H : ℝ≥0 → Ω → ℝ → E} {M : ℝ≥0 → Ω → E}

/-- Elementary stable integrals converge uniformly in probability up to T.
The stopped processes agree through each lower stopping time, including its jump. -/
theorem heat_jump_elementary_limit (h : Pred F H)
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 T H ω ≠ ∞)
    (j : Jump b D H 0 T univ M) : Resolution b D H T M := by
  have fin (n : ℕ) := ne_top_of_le_ne_top (by finiteness : (n:ℝ≥0∞) ≠ ∞)
    (budget_le P α T H n)
  have pred (n : ℕ) := cut_pred h (level_stop h α T n)
  refine ⟨j,level_stop h α T,budget_le P α T H,stopped_jump j h hf,
    fun n _ y => y.unique (stopped_jump j h hf n),?_,
    fun n => approx_exists D b (pred n) (fin n),
    fun n _ _ a => any_approx (stopped_jump j h hf n) (pred n) a,?_⟩
  · filter_upwards [hf] with ω hw
    refine ⟨released hw,fun n k nk t ht => ?_⟩
    rw [halted,halted,min_eq_right ht,min_eq_right (ht.trans (nested nk ω))]
  obtain ⟨e,_,ep,el⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ≥0∞) < 1 from zero_lt_one)
  choose K hk he using fun n => (vector_near b (pred n) (fin n)).2 _ (ep n).1
  choose V hv using fun n => simple_sum D (hk n)
  have err := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds el
    (fun _ => bot_le) (fun n => (he n).le)
  exact ⟨K,V,hv,err,remove_levels j h hf hv err⟩
end Unified.K1.Rect
end
end

open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.K1
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {T : ℝ≥0} {G : Mild.Source}

/-- The time-zero slice is paired with the initial measure separately.
The stochastic integrand is extended by zero at zero and after T. -/
def phi (G : Mild.Source) (T v : ℝ≥0) (y : ℝ) :=
  ∫ s in Ioc (v:ℝ) T, Mild.heat (G.slice s) (s-v) y

theorem phi_kernel (G : Mild.Source) (T v : ℝ≥0) (y : ℝ) :
    phi G T v y = ∫ s in Ioc (v:ℝ) T, ∫ x, heatKernel (s-v) (y-x) * G.g (s,x) := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  change Mild.heat (G.slice s) (s-v) y = _
  rw [Mild.heat,← HeatStart.kernel_scaling (G.slice s) (sub_pos.mpr hs.1) y]
  apply integral_congr_ae
  filter_upwards with x
  rw [← neg_sub y x,heatKernel_neg]
  rfl

theorem initial (G : Mild.Source) (T : ℝ≥0) : G.start T = phi G T 0 := by
  funext y
  simp only [phi, NNReal.coe_zero, sub_zero, Mild.Source.start, Mild.Source.initial]

abbrev scalar (G : Mild.Source) (T : ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) :=
  Gaussian.integrand γ u (G.potential T)

omit m in
theorem scalar_eq (G : Mild.Source) (T : ℝ≥0) (γ : ℝ) (u : Paths.Field Ω)
    (v : ℝ≥0) (ω : Ω) (y : ℝ) :
    scalar G T γ u v ω y =
      if v ∈ Ioc 0 T then phi G T v y * (u v ω y : ℝ)^γ else 0 := by
  by_cases hv : v ∈ Ioc 0 T
  · rw [ite_eq_left hv,scalar,Gaussian.integrand,G.potential_eq T v hv.1]
    rfl
  rw [ite_eq_right hv,scalar,Gaussian.integrand,Conv.potential_off G hv,zero_mul]

omit m in
theorem gaussian_cut_clock (G : Mild.Source) (T : ℝ≥0) (γ : ℝ) (u : Paths.Field Ω)
    (t : ℝ≥0) (ω : Ω) :
    pathEnergy (Tail.Scalar.control 0 T (scalar G T γ u)) t ω =
      Tail.clock 2 0 t (scalar G T γ u) ω := by
  rw [Tail.clock_two]
  simp only [pathEnergy,spatialEnergy,Tail.windowEnergy,NNReal.coe_zero]
  refine lintegral_congr fun s => lintegral_congr fun y => ?_
  by_cases hs : s.toNNReal ∈ Ioc 0 T <;>
    simp [Tail.Scalar.control,timeWindow,hs,scalar_eq,eNorm_pow]

def basis : HilbertBasis Unit ℝ ℝ := (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis

theorem scalar_pred (hu : Paths.PredictableField F.predictable u) (G : Mild.Source)
    (T : ℝ≥0) (γ : ℝ) : Tail.Pred F (scalar G T γ u) := by
  have hp := Tail.Scalar.test_pred (Conv.integrand_pred hu T γ) 0 T (Conv.test G)
  rw [Tail.Scalar.test_eq,Conv.integrand_pair] at hp
  exact hp

/-- A comparison proves finiteness only. The cuts below are recomputed on ℝ. -/
theorem scalar_clock {a : ℝ} (ha : 0 ≤ a) (G : Mild.Source)
    (hf : ∀ᵐ ω ∂P, Tail.clock a 0 T (Conv.integrand T γ u) ω ≠ ∞) :
    ∀ᵐ ω ∂P, Tail.clock a 0 T (scalar G T γ u) ω ≠ ∞ := by
  filter_upwards [hf] with ω hw
  have hc := (ENNReal.rpow_lt_top_of_nonneg ha (show ‖Conv.test G‖ₑ ≠ ∞ from eNorm_ne_top)).ne
  have fin := ENNReal.mul_ne_top hc hw
  unfold Tail.clock at *
  rw [← lintegral_const_mul' _ _ hc] at fin
  refine ne_top_of_le_ne_top fin (lintegral_mono fun s => ?_)
  dsimp only
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun y => ?_
  dsimp only
  rw [← ENNReal.mul_rpow_of_nonneg _ _ ha]
  apply ENNReal.rpow_le_rpow _ ha
  rw [scalar,← Conv.integrand_pair,← ofReal_norm,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [Tail.window]
  split
  · exact norm_inner_le_norm _ _
  · simp only [inner_zero_right,norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

def Identity (G : Mild.Source) (T : ℝ≥0) (μ : FiniteMeasure ℝ)
    (u : Paths.Field Ω) (M : ℝ≥0 → Ω → ℝ) (ω : Ω) :=
  IntegrableOn (G.observe u ω) (Ioc (0:ℝ) T) ∧
  (∫ s in Ioc (0:ℝ) T, G.observe u ω s) = Gaussian.pair μ (phi G T 0) + M T ω

open Gauss.HeatGrid in
theorem gaussian_backward (h : Gaussian.WeakSolution W γ μ X u) (T : ℝ≥0) (G : Mild.Source) :
    ∃ (p : PredictableField F (scalar G T γ u)) (q : LocallySquareIntegrable P (scalar G T γ u))
      (M : ℝ≥0 → Ω → ℝ) (a : ℕ → Mesh P F Unit),
      (∀ᵐ ω ∂P, Tail.clock 2 0 T (scalar G T γ u) ω ≠ ∞) ∧
      Gauss.HeatGrid.Limit W basis T (scalar G T γ u) M ∧
      Tendsto (fun n => energy P (input basis (a n) - layer T (scalar G T γ u) n)) atTop (𝓝 0) ∧
      (∀ n, Tail.Pred F (input basis (a n))) ∧
      Tendsto (fun n => ∫⁻ ω, Tail.clock 2 0 T
        (input basis (a n) - layer T (scalar G T γ u) n) ω ∂P) atTop (𝓝 0) ∧
      TendstoInMeasure P (fun n => run basis W T (a n) T) atTop
        (fun ω => Real.sqrt 2 * localIntegral W p q T ω) ∧
      ∀ᵐ ω ∂P, (∀ t, M t ω = Real.sqrt 2 * localIntegral W p q t ω) ∧ Identity G T μ u M ω := by
  have hp := scalar_pred h.paths.predictable G T γ
  have hf := scalar_clock (by norm_num : (0:ℝ) ≤ 2) G (Conv.weak_gaussian_clock h T)
  obtain ⟨M,j⟩ := Tail.walsh_exists basis W hp hf
  have lim := (Gauss.heat_walsh_elementary_limit j).1
  obtain ⟨a,ha⟩ := lim.diagonal
  have hj := j.scalarize (1:ℝ)
  have eq : (fun s ω y => ⟪(1:ℝ), Tail.window 0 T (scalar G T γ u) s ω y⟫_ℝ) =
      scalar G T γ u := by
    funext s ω y
    by_cases hs : s ∈ Ioc 0 T <;> simp [Tail.window,hs,scalar_eq]
  rw [eq] at hj
  simp only [Real.inner_apply,one_mul] at hj
  obtain ⟨p,q,he⟩ := hj
  obtain ⟨_,_,hd⟩ := h.duality T G
  refine ⟨p,q,M,a,hf,lim,ha,fun n => input_pred basis (a n),?_,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha (fun _ => bot_le)
      (fun n => mean_clock (pred_sub (input_pred basis (a n)) (layer_pred hp T n)) T)
  · have prob : TendstoInMeasure P (fun n => run basis W T (a n) T) atTop (M T) := by
      apply tendstoInMeasure_iff_eNorm.mpr
      intro ε hε hfin
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (lim.probability a ha ε hε hfin) (fun _ => bot_le) fun n => measure_mono ?_
      intro ω hw
      change ε ≤ ⨆ t ≤ T, ‖run basis W T (a n) t ω - M t ω‖ₑ
      exact le_iSup₂_of_le T le_rfl hw
    exact prob.congr_right (he.mono fun ω hw => hw T)
  · filter_upwards [he,hd] with ω hw hd'
    refine ⟨hw,hd'.1,?_⟩
    rw [hw T,← initial]
    exact hd'.2

open Poisson.HeatJump in
theorem stable_backward (h : Stable.LocalWeakSolution D γ μ X u) (T : ℝ≥0) (G : Mild.Source) :
    ∃ (M : ℝ≥0 → Ω → ℝ) (K : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (V : ℕ → ℝ≥0 → Ω → ℝ),
      (∀ᵐ ω ∂P, Tail.clock α.val 0 T (scalar G T γ u) ω ≠ ∞) ∧
      Stable.Compensated D (Stable.timeMarkField γ u (G.potential T)) M ∧
      Resolution basis D (scalar G T γ u) T M ∧
      (∀ n, Tail.Pred F (K n) ∧ SumOn D T (K n) (V n)) ∧
      Tendsto (fun n => budget P α T
        (cut (level α T (scalar G T γ u) n) (scalar G T γ u) - K n)) atTop (𝓝 0) ∧
      TendstoInMeasure P (fun n => V n T) atTop (M T) ∧
      ∀ᵐ ω ∂P, Identity G T μ u M ω := by
  have hp := scalar_pred h.paths.predictable G T γ
  have hf := scalar_clock (zero_lt_one.trans α.property.1).le G (Conv.weak_stable_clock h T)
  obtain ⟨M,j⟩ := Tail.jump_exists basis D hp MeasurableSet.univ hf
  have lim := Rect.heat_jump_elementary_limit hp hf j
  obtain ⟨K,V,hs,ha,hu⟩ := lim.unstopped
  have hj := j.scalarize hp MeasurableSet.univ hf (1:ℝ)
  simp only [Real.inner_apply,one_mul] at hj
  have eq : Stable.markedSlice (fun ω s y => scalar G T γ u s ω y) 0 T univ =
      Stable.timeMarkField γ u (G.potential T) := by
    funext z
    by_cases hz : z.2.1 ∈ Ioc 0 T
    · simp [Stable.markedSlice,Stable.timeMarkField,scalar,Gaussian.integrand,hz]
    · simp [Stable.markedSlice,Stable.timeMarkField,Conv.potential_off G hz,hz]
  rw [eq] at hj
  obtain ⟨I,hi,hd⟩ := h.duality T G
  refine ⟨M,K,V,hf,hj,lim,fun n => ⟨simple_pred (simple_jump basis (hs n)).1,hs n⟩,ha,?_,?_⟩
  · apply tendstoInMeasure_iff_norm.mpr
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hu (ε/2) (half_pos hε)) (fun _ => bot_le) fun n => measure_mono ?_
    intro ω hw
    exact ⟨T,le_rfl,(half_lt_self hε).trans_le hw⟩
  · filter_upwards [hd,hi.unique hj] with ω hw he
    refine ⟨hw.1,?_⟩
    rw [hw.2,he T,initial]

/- For either actual weak solution, with no prescribed stochastic limit.
Only the appropriate implication is used for each driving noise. -/
open Gauss.HeatGrid Poisson.HeatJump in
theorem backward_heat_duality (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (T : ℝ≥0) (G : Mild.Source) :
    (∀ W : WhiteNoise P F, Gaussian.WeakSolution W γ μ X u →
    ∃ (p : PredictableField F (scalar G T γ u)) (q : LocallySquareIntegrable P (scalar G T γ u))
      (M : ℝ≥0 → Ω → ℝ) (a : ℕ → Mesh P F Unit),
      (∀ᵐ ω ∂P, Tail.clock 2 0 T (scalar G T γ u) ω ≠ ∞) ∧
      Gauss.HeatGrid.Limit W basis T (scalar G T γ u) M ∧
      Tendsto (fun n => Gauss.HeatGrid.energy P (input basis (a n) - layer T (scalar G T γ u) n)) atTop (𝓝 0) ∧
      (∀ n, Tail.Pred F (input basis (a n))) ∧
      Tendsto (fun n => ∫⁻ ω, Tail.clock 2 0 T
        (input basis (a n) - layer T (scalar G T γ u) n) ω ∂P) atTop (𝓝 0) ∧
      TendstoInMeasure P (fun n => run basis W T (a n) T) atTop
        (fun ω => Real.sqrt 2 * localIntegral W p q T ω) ∧
      ∀ᵐ ω ∂P, (∀ t, M t ω = Real.sqrt 2 * localIntegral W p q t ω) ∧ Identity G T μ u M ω) ∧
    (∀ (α : Stable.Index) (D : Stable.MarkedPRM α P F), Stable.LocalWeakSolution D γ μ X u →
    ∃ (M : ℝ≥0 → Ω → ℝ) (K : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (V : ℕ → ℝ≥0 → Ω → ℝ),
      (∀ᵐ ω ∂P, Tail.clock α.val 0 T (scalar G T γ u) ω ≠ ∞) ∧
      Stable.Compensated D (Stable.timeMarkField γ u (G.potential T)) M ∧
      Resolution basis D (scalar G T γ u) T M ∧
      (∀ n, Tail.Pred F (K n) ∧ SumOn D T (K n) (V n)) ∧
      Tendsto (fun n => budget P α T
        (cut (level α T (scalar G T γ u) n) (scalar G T γ u) - K n)) atTop (𝓝 0) ∧
      TendstoInMeasure P (fun n => V n T) atTop (M T) ∧
      ∀ᵐ ω ∂P, Identity G T μ u M ω) :=
  ⟨fun _ h => gaussian_backward h T G, fun _ _ h => stable_backward h T G⟩

end Unified.K1
end
