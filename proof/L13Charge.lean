import L13Closed
import L13Continuity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Conv
namespace AnyRank.Caps
open scoped AnyRank.Stability
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16.Unique
open OrderChain.Analytic (domProof diagonal domination)
open OrderChain.Rank (H)
open AnyRank.Innovations (Solution)
set_option maxHeartbeats 750000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {v v' b : ScalarField Ω} {D E : Domain}
  {L : ℝ} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {hD : ValidDomain D} {hE : ValidDomain E}
  {N : ℕ} {β : Fin N → ℝ≥0 → Ω → ℝ} {e : Fin N → ℝ → ℝ}
  {g k : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H}


variable {B : Brownian P F β} {hs : Smooth e} {he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C}
  {σ : Ω → ℝ≥0} {w w' : ScalarField Ω} {Z : ℝ≥0 → Ω → H}
open OrderChain.Spatial (heat source)
open AnyRank.Refinement (Time Ito innovation)

open OrderChain.Analytic (op op_comp mask time_limit)
open AnyRank.Refinement (Closed Random part part_ae applyTime)
open AnyRank.Innovations (sqnorm)
variable {R : Profile} {W : Driver P F R} {s : ℝ≥0}

def charge (v : ScalarField Ω) (p : ℝ × Ω) :=
  ∫⁻ y : ℝ, ‖zeroExtendField v (p.1,p.2,y) ^ 2‖ₑ

lemma charge_meas (hv : PredictableField F v) : Measurable (charge v) := by
  have hm : Measurable (fun p : (ℝ × Ω) × ℝ =>
      ‖zeroExtendField v (p.1.1,p.1.2,p.2) ^ 2‖ₑ) :=
    ((hv.measurable_zeroExtend.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).pow_const 2).enorm
  exact hm.lintegral_prod_right'

lemma charge_eq {r : ℝ} {ω : Ω} {x : H} (hr : 0 ≤ r)
    (hx : ⇑x =ᵐ[volume] v r.toNNReal ω) :
    (charge v (r,ω)).toReal = ‖x‖ ^ 2 := by
  rw [sqnorm]
  have hi : Integrable (fun y => ‖x y‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜:=ℝ) x x
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    hi.aestronglyMeasurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hx] with y hy
  simp only [zeroExtendField,ite_eq_left hr,hy,ofReal_norm,eNorm_pow,
    ENNReal.ofReal_pow (norm_nonneg _)]

variable {n : ℕ} {x : Ω → H}

lemma charge_path (hv : PredictableField F v) (hσ : IsStoppingTime F (liftTime σ))
    (h : ∀ ω, liftTime σ ω ≤ energyStop v n ω) (ω : Ω) :
    Integrable (fun r : ℝ => (charge (stopField (liftTime σ) v) (r,ω)).toReal) ∧
      (∫ r : ℝ, (charge (stopField (liftTime σ) v) (r,ω)).toReal) ≤ (n:ℝ) := by
  let f := fun r : ℝ => charge (stopField (liftTime σ) v) (r,ω)
  have hm : Measurable f := (charge_meas (hv.stopField hσ)).comp
    (measurable_id.prodMk measurable_const)
  have hl : (∫⁻ r, f r) ≤ (n:ℝ≥0∞) := cost_le v n h ω
  have ht := hl.trans_lt (ENNReal.natCast_lt_top n)
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable ht.ne,?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm ht.ne)]
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) hl

lemma charge_finite (hv : PredictableField F v) (hσ : IsStoppingTime F (liftTime σ))
    (h : ∀ ω, liftTime σ ω ≤ energyStop v n ω) :
    Integrable (fun p => (charge (stopField (liftTime σ) v) p).toReal) (volume.prod P) := by
  have hm := charge_meas (hv.stopField hσ)
  apply integrable_toReal_of_lintegral_ne_top hm.aemeasurable
  rw [lintegral_prod _ hm.aemeasurable,lintegral_lintegral_swap (f:=fun r ω => charge (stopField (liftTime σ) v) (r,ω)) hm.aemeasurable]
  have hu : ∀ ω, ∫⁻ r : ℝ, charge (stopField (liftTime σ) v) (r,ω) ≤ (n:ℝ≥0∞) :=
    cost_le v n h
  apply ne_of_lt
  refine lt_of_le_of_lt (lintegral_mono hu) ?_
  simp

lemma charge_capped {r : ℝ} {ω : Ω} (hr : 0 < r)
    (hg : ⇑(g ω r) =ᵐ[volume] w r.toNNReal ω) :
    (charge (stopField (liftTime σ) w) (r,ω)).toReal = ‖capped σ g ω r‖ ^ 2 := by
  apply charge_eq hr.le
  by_cases h : r ≤ (σ ω:ℝ)
  · simp only [capped,indicator_of_mem (show r ∈ Ioc (0:ℝ) (σ ω:ℝ) from ⟨hr,h⟩)]
    filter_upwards [hg] with y hy
    simp only [hy,stopField,liftTime,WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe,h,Real.toNNReal_pos,hr,and_self,if_true]
  rw [capped,indicator_of_notMem (show r ∉ Ioc (0:ℝ) (σ ω:ℝ) from fun h' => h h'.2)]
  filter_upwards [Lp.coeFn_zero ℝ 2 volume] with y hy
  simp only [hy,stopField,liftTime,WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe,h,and_false,if_false,Pi.zero_apply]

end AnyRank.Caps
#print axioms AnyRank.Caps.charge_finite
#print axioms AnyRank.Caps.charge_capped
