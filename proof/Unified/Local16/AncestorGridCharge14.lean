import Unified.Local16.AncestorWienerGlue14
import Unified.Local16.AncestorMarginal14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open Exterior

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E} {f : Reader E}

def gridStart (t : ℝ≥0) := t-(h 3).toNNReal
def gridRem (N : ℕ) (t : ℝ≥0) (i : ℕ) := t-Unified.AncestorWiener.clock N t i

theorem clock_le (N : ℕ) (t : ℝ≥0) (i : ℕ) : Unified.AncestorWiener.clock N t i ≤ t := by
  unfold Unified.AncestorWiener.clock Exterior.grid
  split
  · exact tsub_le_self
  · exact le_rfl

theorem gridCut_eq {N : ℕ} {t : ℝ≥0} (hn : 3 ≤ N) (i : ℕ) (hi : i ≤ N-2) :
    cutTime (gridStart t) (gridDur N t) i = Unified.AncestorWiener.clock N t i := by
  induction i with
  | zero => simpa [cutTime,gridStart] using (Unified.AncestorWiener.clock_zero hn (t:=t)).symm
  | succ i ih =>
    rw [cutTime_succ,ih (by omega),gridDur,if_pos (by omega),Unified.AncestorWiener.clock_gap]

theorem gridRem_step {N : ℕ} {t : ℝ≥0} (i : ℕ) (hi : i < N-2) :
    gridRem N t i = gridDur N t i + gridRem N t (i+1) := by
  have hc : Unified.AncestorWiener.clock N t i ≤ Unified.AncestorWiener.clock N t (i+1) :=
    Exterior.mono N t (by omega)
  apply NNReal.eq
  rw [gridRem,gridRem,gridDur,if_pos hi,Unified.AncestorWiener.gap,
    NNReal.coe_add,NNReal.coe_sub (clock_le N t i),
    NNReal.coe_sub hc,NNReal.coe_sub (clock_le N t (i+1))]
  ring

theorem gridRem_end {N : ℕ} {t : ℝ≥0} (hn : 3 ≤ N) : gridRem N t (N-2)=0 := by
  rw [gridRem,Unified.AncestorWiener.clock_end hn,tsub_self]

theorem gridStart_rem (N : ℕ) (t : ℝ≥0) (hn : 3 ≤ N) :
    gridStart t+gridRem N t 0=t := by
  unfold gridStart gridRem
  rw [← Unified.AncestorWiener.clock_zero hn (t:=t)]
  exact add_tsub_cancel_of_le (clock_le N t 0)

def gridCharge (p : FM × FM) (N : ℕ) (t : ℝ≥0) (y L ζ m : ℝ)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    (n j : ℕ) : E → ℝ :=
  futureCharge (Metric.ball y (r N)) ζ m (Unified.AncestorWiener.region y L)
    (gridDur N t) (gridRem N t) kit (initHistory f p (gridStart t)) init.g n j

theorem gridCharge_meas (hf : Measurable f) (p : FM × FM) (N : ℕ) (t : ℝ≥0)
    (y L ζ m : ℝ) (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    (n j : ℕ) : Measurable (gridCharge p N t y L ζ m init kit n j) :=
  futureCharge_meas hf measurableSet_ball ζ m _ (fun _ => measurableSet_ball) _ _ kit
    (initHistory_meas hf p (gridStart t)) init.preserving n j

theorem gridCharge_int (hf : Measurable f) (p : FM × FM) (N : ℕ) (t : ℝ≥0)
    (y L : ℝ) {ζ m : ℝ} (hζ : 0 < ζ) (hm : 0 < m)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    (n j : ℕ) : Integrable (gridCharge p N t y L ζ m init kit n j) ρ :=
  (integrable_const (1/m)).mono' (gridCharge_meas hf p N t y L ζ m init kit n j).aestronglyMeasurable
    (ae_of_all _ fun _ => edgeWeight_abs _ hζ hm _)

theorem gridCharge_nonneg (hf : RepresentsFamily sol ρ K f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) (N : ℕ) (t : ℝ≥0)
    (y L : ℝ) {ζ m : ℝ} (hζ : 0 < ζ) (hm : 0 < m)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n))
    (n j : ℕ) (hj : j < 2^n) : ∀ᵐ z ∂ρ, 0 ≤ gridCharge p N t y L ζ m init kit n j z :=
  futureCharge_nonneg hf _ hζ hm _ (fun _ => measurableSet_ball) _ _ kit
    (initHistory_meas hf.measurable p (gridStart t)) init.preserving (initHistory_indep p (gridStart t) init)
    (initHistory_order hf p ho (gridStart t)) n j hj

/-- At the terminal level the charge indeed uses the terminal adjacent
measure pair (zero remaining duration), rather than a fresh read. -/
theorem gridCharge_terminal (hf : Measurable f) (hzero : ReaderInitial ρ f)
    (p : FM × FM) {N : ℕ} {t : ℝ≥0} (hn : 3 ≤ N) (y L ζ m : ℝ)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n)) (j : ℕ) :
    ∀ᵐ z ∂ρ, gridCharge p N t y L ζ m init kit (N-2) j z =
      edgeWeight (Metric.ball y (r N)) ζ m (rowEdge
        (historySeq (Unified.AncestorWiener.region y L) (gridDur N t) kit (initHistory f p (gridStart t))
          init.g (N-2) z) (N-2) j) := by
  let M := N-2
  let U := historySeq (Unified.AncestorWiener.region y L) (gridDur N t) kit
    (initHistory f p (gridStart t)) init.g M
  let Z := noiseSeq (gridDur N t) kit init.g M
  have hU := historySeq_meas hf (Unified.AncestorWiener.region y L) (fun _ => measurableSet_ball)
    (gridDur N t) kit (initHistory_meas hf p (gridStart t)) init.preserving M
  have hZ := noiseSeq_preserving (gridDur N t) kit init.preserving M
  have hUZ := historySeq_indep hf (Unified.AncestorWiener.region y L) (fun _ => measurableSet_ball)
    (gridDur N t) kit (initHistory_meas hf p (gridStart t)) init.preserving (initHistory_indep p (gridStart t) init) M
  have hv (j : ℕ) : Measurable (fun H : History => H M j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply M)
  have h0 (j : ℕ) : ∀ᵐ z ∂ρ, readState f (U z M j) 0 (Z z) = U z M j :=
    random_reader_initial hf hzero ((hv j).comp hU) hZ (hUZ.comp (hv j) measurable_id)
  filter_upwards [h0 j,h0 (j+1)] with z h1 h2
  unfold gridCharge futureCharge
  change edgeWeight _ ζ m (readState f (U z M j) (gridRem N t M) (Z z),
    readState f (U z M (j+1)) (gridRem N t M) (Z z)) =
      edgeWeight _ ζ m (U z M j,U z M (j+1))
  rw [show gridRem N t M=0 from gridRem_end hn,h1,h2]

/-- All terminal label weights telescope to the original root-pair
terminal payoff difference. In particular this is the exact marginal
needed for the original coarse-test lower bound and biased high count. -/
theorem gridCharge_total (hf : Measurable f) (p : FM × FM) {N : ℕ} {t : ℝ≥0}
    (hn : 3 ≤ N) (y L ζ m : ℝ) (init : ShiftKit ρ f (gridStart t))
    (kit : ∀ n, ShiftKit ρ f (gridDur N t n)) :
    ∀ᵐ z ∂ρ, (∑ j ∈ Finset.range (2^(N-2)), gridCharge p N t y L ζ m init kit (N-2) j z) =
      edgeWeight (Metric.ball y (r N)) ζ m (rootPair f p t z) := by
  let M := N-2
  have hc := futureCharge_descendants (ρ:=ρ) (P:=ρ) hf (Metric.ball y (r N)) ζ m
    (Unified.AncestorWiener.region y L) (fun _ => measurableSet_ball) (gridDur N t)
    (gridRem N t) kit (initHistory_meas hf p (gridStart t)) init.preserving (initHistory_indep p (gridStart t) init)
    M 0 0 M (fun i hi => gridRem_step i hi) (by simp)
  filter_upwards [hc,init_lower_future hf p (gridStart t) init (Unified.AncestorWiener.region y L)
    (fun _ => measurableSet_ball) (gridDur N t) kit 0,
    init_upper_future hf p (gridStart t) init (Unified.AncestorWiener.region y L)
    (fun _ => measurableSet_ball) (gridDur N t) kit 0] with z hcz hlo hup
  simp only [zero_add,zero_mul] at hcz
  change (∑ j ∈ Finset.range (2^M), gridCharge p N t y L ζ m init kit M j z) = _
  change (∑ j ∈ Finset.range (2^M), gridCharge p N t y L ζ m init kit M j z) =
    gridCharge p N t y L ζ m init kit 0 0 z at hcz
  rw [hcz]
  have e : cutTime (gridStart t) (gridDur N t) 0 + gridRem N t 0 = t := by
    simpa [cutTime] using gridStart_rem N t hn
  have h1 := hlo (gridRem N t 0)
  have h2 := hup (gridRem N t 0)
  rw [e] at h1 h2
  unfold gridCharge futureCharge rootPair
  change edgeWeight _ ζ m
      (readState f (historySeq (Unified.AncestorWiener.region y L) (gridDur N t) kit
        (initHistory f p (gridStart t)) init.g 0 z 0 0) (gridRem N t 0) (noiseSeq (gridDur N t) kit init.g 0 z),
       readState f (historySeq (Unified.AncestorWiener.region y L) (gridDur N t) kit
        (initHistory f p (gridStart t)) init.g 0 z 0 1) (gridRem N t 0) (noiseSeq (gridDur N t) kit init.g 0 z)) =
    edgeWeight _ ζ m (readState f p.1 t z,readState f p.2 t z)
  rw [h1]
  exact congrArg (fun x => edgeWeight _ ζ m (readState f p.1 t z,x)) (by simpa using h2)

theorem gridCharge_total_integral (hf : Measurable f) (p : FM × FM) {N : ℕ} {t : ℝ≥0}
    (hn : 3 ≤ N) (y L : ℝ) {ζ m : ℝ} (hζ : 0 < ζ)
    (init : ShiftKit ρ f (gridStart t)) (kit : ∀ n, ShiftKit ρ f (gridDur N t n)) :
    (∫ z, ∑ j ∈ Finset.range (2^(N-2)), gridCharge p N t y L ζ m init kit (N-2) j z ∂ρ) =
      (readerF ρ f (Metric.ball y (r N)) ζ t p.1-readerF ρ f (Metric.ball y (r N)) ζ t p.2)/m := by
  exact (integral_congr_ae (gridCharge_total hf p hn y L ζ m init kit)).trans
    (readerCharge_integral hf measurableSet_ball hζ t p)

#print axioms gridCut_eq
#print axioms gridRem_step
#print axioms gridCharge_terminal
#print axioms gridCharge_total
#print axioms gridCharge_total_integral
end Unified.Local16.Ancestor14
