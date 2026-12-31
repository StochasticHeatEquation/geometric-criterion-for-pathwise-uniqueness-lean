import Unified.Local20.RestrictHeat
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Read the weighted field by shrinking balls lying strictly in the past.
The center is countably valued so only deterministic past observations
are needed. The underlying metric on the plane is the maximum metric. -/
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local20.Past

abbrev Plane := ℝ × ℝ
def domain : Set Plane := Icc 0 1 ×ˢ univ
theorem domain_meas : MeasurableSet domain := measurableSet_Icc.prod MeasurableSet.univ

theorem domain_vol : (volume : Measure Plane).restrict domain = slab := by
  rw [Measure.volume_eq_prod ℝ ℝ,domain,← Measure.prod_restrict,Measure.restrict_univ]

def radius (n : ℕ) := 1 / ((n:ℝ) + 1)
theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

def window (n : ℕ) (p : Plane) : Set Plane :=
  Ioo (p.1 - 3 * radius n) (p.1 - 2 * radius n) ×ˢ Ioo (p.2 - radius n) (p.2 + radius n)

theorem found (n : ℕ) (p : Plane) : ∃ i, denseSeq Plane i ∈ window n p := by
  have h := radius_pos n
  exact (denseRange_denseSeq Plane).exists_mem_open (isOpen_Ioo.prod isOpen_Ioo)
    ((nonempty_Ioo.mpr (by linarith)).prod (nonempty_Ioo.mpr (by linarith)))

open scoped Classical in
def center (n : ℕ) (p : Plane) := denseSeq Plane (Nat.find (found n p))

theorem center_mem (n : ℕ) (p : Plane) : center n p ∈ window n p := by
  classical
  exact Nat.find_spec (found n p)

theorem center_close (n : ℕ) (p : Plane) :
    p ∈ closedBall (center n p) (3 * radius n) := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := center_mem n p
  have h := radius_pos n
  rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
  constructor <;> constructor <;> linarith

def cutoff (n : ℕ) (q : Plane) := (q.1 + radius n).toNNReal

theorem strictly_past (n : ℕ) (p : Plane) (hp : 0 < p.1) :
    (cutoff n (center n p) : ℝ) < p.1 := by
  have hh := (center_mem n p).1.2
  have h := radius_pos n
  change max ((center n p).1 + radius n) 0 < p.1
  exact max_lt (by linarith) hp

def obs (n : ℕ) (q : Plane) (Y : Hilbert) :=
  (volume.real (closedBall q (radius n)))⁻¹ * ∫ z in closedBall q (radius n), Y z ∂slab

theorem obs_limit (Y : Hilbert) :
    ∀ᵐ p ∂slab, Tendsto (fun n => obs n (center n p) Y) atTop (𝓝 (Y p)) := by
  have hm : MemLp (domain.indicator Y) 2 volume := by
    rw [memLp_indicator_iff_restrict domain_meas.nullMeasurableSet,domain_vol]
    exact Lp.memLp Y
  have hl := IsUnifLocDoublingMeasure.ae_tendsto_average volume
    (hm.locallyIntegrable (by norm_num)) 3
  have ht : Tendsto radius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall radius_pos⟩
  have ha : ∀ᵐ p ∂slab, p ∈ domain := by
    rw [← domain_vol]
    exact ae_restrict_mem domain_meas
  filter_upwards [ae_mono slab_le hl,ha] with p hp h
  have hv := hp (fun n => center n p) radius ht (Eventually.of_forall fun n => center_close n p)
  rw [indicator_of_mem h] at hv
  refine hv.congr' (Eventually.of_forall fun n => ?_)
  rw [setAverage_eq,integral_indicator domain_meas, Measure.restrict_comm domain_meas,
    domain_vol,smul_eq_mul]
  rfl

end Unified.Local20.Past

#check Unified.Local20.Past.obs_limit
#print axioms Unified.Local20.Past.strictly_past
#print axioms Unified.Local20.Past.obs_limit
