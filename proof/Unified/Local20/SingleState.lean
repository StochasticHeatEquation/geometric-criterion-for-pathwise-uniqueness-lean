import Unified.Local20.CapOrder
import Unified.Local20.PastRead
import Unified.Local20.PastJump

/-! Square Picard space with exponential time discount on the unit slab. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
def w (η : ℝ) (y : Plane) := Real.exp (-η * y.1)

theorem w_pos (η : ℝ) (y : Plane) : 0 < w η y := Real.exp_pos _
theorem w_meas (η : ℝ) : Measurable (w η) := by unfold w; fun_prop

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {η : ℝ} {H V : ℝ≥0 → Ω → ℝ → ℝ}

def Represents (P : Measure Ω) (η : ℝ) (Y : Ω → Hilbert) (H : ℝ≥0 → Ω → ℝ → ℝ) :=
  ∀ᵐ ω ∂P, Y ω =ᵐ[slab] w η • view H ω

def Space (P : Measure Ω) (F : Filtration ℝ≥0 m) (η : ℝ) : Set (Lp Hilbert 2 P) :=
  {Y | ∃ H, PredictableField F H ∧ Represents P η Y H}

theorem zero_mem (P : Measure Ω) (F : Filtration ℝ≥0 m) (η : ℝ) :
    0 ∈ Space P F η := by
  refine ⟨0,measurable_const,?_⟩
  filter_upwards [Lp.coeFn_zero Hilbert 2 P] with ω hw
  rw [hw,Pi.zero_apply,show view (0 : ℝ≥0 → Ω → ℝ → ℝ) ω = 0 from rfl,smul_zero]
  exact Lp.coeFn_zero ℝ 2 slab

theorem closed (P : Measure Ω) (F : Filtration ℝ≥0 m) (η : ℝ) :
    IsClosed (Space P F η) := by
  apply isClosed_of_closure_subset
  intro v hv
  choose u hu hd using fun n : ℕ => Metric.mem_closure_iff.mp hv ((1/2:ℝ)^n) (by positivity)
  have h : Summable fun n => ‖u n - v‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    intro n
    rw [← dist_eq_norm,dist_comm]
    exact (hd n).le
  unfold Space at hu
  simp only [mem_ofPred_eq] at hu
  choose X hp he using hu
  let L := fun (s : ℝ≥0) (ω : Ω) (x : ℝ) => limUnder atTop (fun n => X n s ω x)
  refine ⟨L, ?_, ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have h' (n : ℕ) : Measurable (fun q : (ℝ≥0 × Ω) × ℝ => X n q.1.1 q.1.2 q.2) := hp n
    exact (StronglyMeasurable.limUnder (l := atTop) (fun n => (h' n).stronglyMeasurable)).measurable
  · filter_upwards [ae_summable_error h,ae_all_iff.mpr he] with ω hs hw
    filter_upwards [ae_summable_error (u := fun n => u n ω) (v := v ω) hs,
      ae_all_iff.mpr hw] with z hz heq
    have hl : Tendsto (fun n => u n ω z) atTop (𝓝 (v ω z)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hz.tendsto_atTop_zero
    have h₀ := (w_pos η z).ne'
    have hx : Tendsto (fun n => view (X n) ω z) atTop (𝓝 (v ω z / w η z)) := by
      refine (hl.div_const _).congr' (Eventually.of_forall fun n => ?_)
      rw [heq n]
      exact mul_div_cancel_left₀ _ h₀
    change v ω z = w η z * limUnder atTop (fun n => view (X n) ω z)
    rw [hx.limUnder_eq,mul_div_cancel₀ _ h₀]

def Known (F : Filtration ℝ≥0 m) (Y : Ω → Hilbert) :=
  ∀ n q, Measurable[F (Past.cutoff n q)] (fun ω => ⟪Past.test n q,Y ω⟫_ℝ)

theorem read {Y : Ω → Hilbert} (h : Known F Y) (η : ℝ) (P : Measure Ω) :
    ∃ H, PredictableField F H ∧ Represents P η Y H := by
  have ho (n q) : Measurable[F (Past.cutoff n q)] (fun ω => Past.obs n q (Y ω)) := by
    simp only [Past.obs,← Past.test_eq]
    exact measurable_const.mul (h n q)
  let H := fun (s : ℝ≥0) ω x => weight (s,x) * Past.read Y ω (s,x) / w η (s,x)
  refine ⟨H,?_,?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => (z.1.1:ℝ)) :=
      NNReal.continuous_coe.measurable.comp
        ((Picard.predictable_time (F := F)).comp measurable_fst)
    have hz := ht.prodMk measurable_snd
    exact ((measurable_weight.comp hz).mul (Past.read_pred ho)).div ((w_meas η).comp hz)
  · filter_upwards with ω
    filter_upwards [Past.read_rep Y ω,slab_time_ae] with z he ht
    change Y ω z = w η z * H z.1.toNNReal ω z.2
    simp only [H,Real.coe_toNNReal _ ht.1,Prod.mk.eta,mul_div_cancel₀ _ (w_pos η z).ne']
    exact he

theorem sq_norm {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {f : A → E} {μ : Measure A} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf

def energy (P : Measure Ω) (η : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) :=
  ∫⁻ ω, ∫⁻ y, ‖w η y * view H ω y‖ₑ ^ 2 ∂slab ∂P

theorem rep_energy {Y : Lp Hilbert 2 P} (h : Represents P η Y H) :
    ‖Y‖ₑ ^ 2 = energy P η H := by
  rw [Lp.eNorm_def,sq_norm (Lp.aestronglyMeasurable Y)]
  apply lintegral_congr_ae
  filter_upwards [h] with ω hw
  rw [Lp.eNorm_def,sq_norm (Lp.aestronglyMeasurable (Y ω))]
  apply lintegral_congr_ae
  filter_upwards [hw] with y hy
  rw [hy]
  rfl

theorem rep_sub {X Y : Lp Hilbert 2 P} (hx : Represents P η X H) (hy : Represents P η Y V) :
    Represents P η (X-Y : Lp Hilbert 2 P) (H-V) := by
  filter_upwards [hx,hy,Lp.coeFn_sub X Y] with ω h1 h2 h3
  rw [h3,Pi.sub_apply]
  filter_upwards [h1,h2,Lp.coeFn_sub (X ω) (Y ω)] with z he hk hl
  rw [hl,Pi.sub_apply,he,hk]
  exact (mul_sub (w η z) (view H ω z) (view V ω z)).symm

end Unified.Local20.Single
