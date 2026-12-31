import DotBias6.QCut
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F}

def tiny (g : Ω × Point → ℝ) (z : Ω × Point) := if |g z| ≤ 1 then g z else 0
def seen (g : Ω × Point → ℝ) (z : Ω × Point) : ℝ := if 1 < |g z| then 1 else 0
def nBig (D : MarkedPRM a P F) (g : Ω × Point → ℝ) (ω : Ω) :=
  ∫⁻ p, ENNReal.ofReal (seen g (ω,p)) ∂D.N ω

theorem tiny_window (c : QCamp D Q R T) (w : QWindow a F R v g) :
    QWindow a F R v (tiny g) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : MarkedPredictable F (tiny g) :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp w.orig.pred)
      measurable_const) w.orig.pred measurable_const
  apply w.dom c h
  intro z
  unfold tiny
  split <;> simp

theorem tiny_bound (g : Ω × Point → ℝ) (z : Ω × Point) : |tiny g z| ≤ 1 := by
  unfold tiny
  split <;> simp_all

theorem tiny_cost (c : QCamp D Q R T) (g : Ω × Point → ℝ) (z : Ω × Point) :
    (1+tiltB R z)*(tiny g z)^2 ≤ fee (|g z|/1) (tiltB R z) ∧
    |weighted R (tiny g) z - g z| ≤ fee (|g z|/1) (tiltB R z) ∧
    weighted R (seen g) z ≤ fee (|g z|/1) (tiltB R z) := by
  have hb := c.nonneg z
  have hn : 0 ≤ fee (|g z|/1) (tiltB R z) := by unfold fee; positivity
  by_cases h : |g z| ≤ 1
  · obtain ⟨h1,h2⟩ := fee_small (abs_nonneg _) hb h
    rw [div_one] at hn ⊢
    rw [sq_abs] at h1
    simpa only [weighted,tiny,seen,if_pos h,if_neg h.not_gt,
      show (1+tiltB R z)*g z - g z = tiltB R z * g z by ring,abs_mul,abs_of_nonneg hb,mul_zero]
      using (show (1+tiltB R z)*g z^2 ≤ fee |g z| (tiltB R z) ∧
        tiltB R z * |g z| ≤ fee |g z| (tiltB R z) ∧ 0 ≤ fee |g z| (tiltB R z) from ⟨h1,h2,hn⟩)
  · have hx := lt_of_not_ge h
    obtain ⟨h1,h2⟩ := fee_large hb hx.le
    simp [weighted,tiny,seen,h,hx,h1,h2,show 0 ≤ fee |g z| (tiltB R z) by simpa using hn]

theorem big_cost (c : QCamp D Q R T) (w : QWindow a F R v g) (hv : v ≤ T) :
    Q {ω | 1 ≤ nBig D g ω} ≤ ∫⁻ ω, riskQ a R g 1 ω ∂Q := by
  have hp : MarkedPredictable F (seen g) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.ite (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp w.orig.pred)) measurable_const measurable_const
  have hm : AEMeasurable (nBig D g) Q := c.meas hp
  have hx := meas_ge_le_lintegral_div hm one_ne_zero ENNReal.one_ne_top
  rw [div_one] at hx
  refine hx.trans ?_
  unfold nBig
  rw [c.test hp (fun z ht => by simp [seen,w.stop z (hv.trans_lt ht)])]
  exact lintegral_mono fun ω => lintegral_mono fun p =>
    ENNReal.ofReal_le_ofReal (tiny_cost c g (ω,p)).2.2

theorem no_large (c : QCamp D Q R T) (w : QWindow a F R v g) :
    ∀ᵐ ω ∂Q, nBig D g ω < 1 → (fun p => g (ω,p)) =ᵐ[D.N ω] fun p => tiny g (ω,p) := by
  filter_upwards [c.ac.ae_le D.unit_atoms] with ω ha h
  let U := {p : Point | 1 < |g (ω,p)|}
  have hm : MeasurableSet U := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (w.orig.pred.measurable.comp measurable_prodMk_left))
  have he : nBig D g ω = D.N ω U := by
    rw [← lintegral_indicator_one hm]
    apply lintegral_congr
    intro p
    by_cases hp : 1 < |g (ω,p)| <;> simp [U,seen,hp]
  rw [he] at h
  filter_upwards [ha] with p hp
  have hh : |g (ω,p)| ≤ 1 := le_of_not_gt fun hx =>
    h.not_ge (hp.trans (measure_mono (singleton_subset_iff.mpr hx)))
  simp [tiny,hh]

#print axioms tiny_cost
#print axioms no_large
#print axioms big_cost
end DotBias6
