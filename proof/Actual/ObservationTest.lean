import Actual.FiniteObservation
import Actual.ReadingsLaw
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}

def slope (t : ℝ≥0) (g : ℝ →ᵇ ℝ) (e : Space) :=
  1/2 * (∫ s in Ioc (0:ℝ) (t:ℝ), pairing read g e s)

theorem slope_cont (t : ℝ≥0) (g : ℝ →ᵇ ℝ) : Continuous (slope t g) := by
  have hc := pair_cont coords.toL1Read t.val_nonneg g (w:=fun _ => 1)
    measurable_const (fun _ _ => le_rfl)
  simp only [one_mul] at hc
  exact continuous_const.mul hc

theorem slope_eq {e : Ω → Space} (hr : represents P read e v) (t : ℝ≥0) (g : ℝ →ᵇ ℝ) :
    ∀ᵐ ω ∂P, slope t g (e ω) =
      1/2 * (∫ s in Ioc (0:ℝ) (t:ℝ), ∫ x, (v s.toNNReal ω x:ℝ) * g x) := by
  filter_upwards [hr] with ω hw
  refine congrArg (fun r : ℝ => 1/2*r) (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hw] with s hs
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [hx]

theorem within_cut (f : ℝ →ᵇ ℝ) {n : ℕ} (ht : t < n) : Within n (block 0 t f) :=
  fun _ hz => indicator_of_notMem (s:=Ioc 0 t) (fun h => hz ⟨h.1,h.2.trans_lt ht⟩) _

theorem good_cut (t : ℝ≥0) (f : ℝ →ᵇ ℝ) : Good (block 0 t f) := by
  simpa using block_good 0 t 1 f

def bias (k : ℕ) (μ : FiniteMeasure ℝ) (i : ℕ) :=
  ∫ x, HeatStart.evolve μ (1/(k:ℝ)) x * probe i x

variable [IsProbabilityMeasure P] [F.IsComplete P] (D : MarkedPRM δ P F) (L : Layer δ k)
  (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "vₖ" => stage D L μ b hk hg

theorem finite_test (ht : 0 < t) (i : ℕ) :
    ∀ᵐ ω ∂P, readings (observation D L μ b hk hg t ω) i =
      bias k μ i + slope t (generator i) (path vₖ ω) +
        pre D L b γ vₖ (block 0 t (probe i)) ω := by
  filter_upwards [finite_identity D L μ b hk hg,
    slope_eq (stage_rep D L μ b hk hg) t (generator i)] with ω hw hs
  rw [hs]
  exact (hw t ht).2 _ _ (valid_probe i)

theorem observation_meas (h : Admissible a γ) (ht : 0 < t) :
    Measurable (observation D L μ b hk hg t) := by
  apply measurable_readings
  intro i
  obtain ⟨N,hN⟩ := exists_nat_gt t
  have hv := stage_pred D L μ b hk hg
  have hp := path_meas (P:=P) hv (stage_rep D L μ b hk hg)
  have hn := pre_meas D L b h (good_cut t (probe i)) (within_cut _ hN) hv
  exact meas_ae (P:=P) (F:=F)
    ((measurable_const.add ((slope_cont t (generator i)).measurable.comp hp)).add hn)
    (finite_test D L μ b hk hg ht i)

end SHEClosed.Actual.Slice
