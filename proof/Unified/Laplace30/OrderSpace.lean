import Unified.Laplace30.OrderTests
import Unified.Local16.GapMeasure
import Actual.MeasureOrder

/-! First extension. A single inequality of finite measures on the real
line works for every bounded nonnegative Borel spatial test. -/
open MeasureTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {G Y Z : Ω → State}
    {g : ℝ → ℝ} {B : ℝ} {ψ : Ω → ℝ}

def tilt (P : Measure Ω) (ψ : Ω → ℝ) :=
  P.withDensity (fun ω => ENNReal.ofReal (ψ ω))

structure Reads (P : Measure Ω) (G : Ω → State) : Prop where
  meas : Measurable G
  int : ∀ {f : ℝ → ℝ} {L : ℝ}, Test f L → Integrable (fun ω => obs f (G ω)) P

structure Weight (ψ : Ω → ℝ) : Prop where
  meas : Measurable ψ
  nn : ∀ ω, 0 ≤ ψ ω
  bdd : ∃ C : ℝ, ∀ ω, ψ ω ≤ C

theorem Weight.mul {u : Ω → ℝ} (h : Weight ψ) (hi : Integrable u P) :
    Integrable (fun ω => u ω * ψ ω) P := by
  obtain ⟨C,hC⟩ := h.bdd
  exact hi.mul_bdd h.meas.aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (h.nn ω)).le.trans (hC ω))

theorem Reads.tilted (h : Reads P G) (w : Weight ψ) : Reads (tilt P ψ) G := by
  refine ⟨h.meas,?_⟩
  intro f L hf
  unfold tilt
  rw [integrable_withDensity_iff w.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (w.nn _)]
  exact w.mul (h.int hf)

theorem Reads.finite (h : Reads P G) : IsFiniteMeasure (Local16.meanMeasure P G) := by
  have one : Test (fun _ => (1:ℝ)) 1 :=
    ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩
  have he (η : State) : obs (fun _ => 1) η = (η.mass : ℝ) := by
    rw [obs,integral_const,smul_eq_mul,mul_one,Measure.real,← FiniteMeasure.ennreal_mass,
      ENNReal.coe_toReal]
  apply Local16.mean_finite h.meas
  simpa only [he] using h.int one

theorem Reads.integral (h : Reads P G) (hg : Test g B) :
    (∫ x, g x ∂Local16.meanMeasure P G) = ∫ ω, obs g (G ω) ∂P :=
  Local16.mean_integral h.meas hg.measurable hg.nonneg hg.norm (h.int hg)

theorem Reads.weighted (h : Reads P G) (w : Weight ψ) (hg : Test g B) :
    (∫ x, g x ∂Local16.meanMeasure (tilt P ψ) G) = ∫ ω, obs g (G ω) * ψ ω ∂P := by
  rw [(h.tilted w).integral hg,tilt,integral_withDensity_eq_integral_toReal_smul
    w.meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with ω
  rw [ENNReal.toReal_ofReal (w.nn ω),smul_eq_mul,mul_comm]

theorem Test.bcf (g : ℝ →ᵇ ℝ) (h : ∀ t, 0 ≤ g t) : Test g ‖g‖ :=
  ⟨g.continuous.measurable,h,fun t => (le_abs_self _).trans (g.norm_coe_le_norm t)⟩

/-- G is the original difference, Z the ordinary solution from ν, and
ψ the observation of the lower solution. No independent replacement of
the joint pair G,Y is made. -/
theorem spatial_order (hG : Reads P G) (hZ : Reads P Z) (w : Weight ψ)
    (h : ∀ q : ℝ →ᵇ ℝ, (∀ t, 0 ≤ q t) →
      (∫ ω, obs q (G ω) * ψ ω ∂P) ≤ (∫ ω, obs q (Z ω) ∂P) * ∫ ω, ψ ω ∂P) :
    Local16.meanMeasure (tilt P ψ) G ≤
      (∫ ω, ψ ω ∂P).toNNReal • Local16.meanMeasure P Z := by
  let := (hG.tilted w).finite
  let := hZ.finite
  let L : State := ⟨Local16.meanMeasure (tilt P ψ) G,inferInstance⟩
  let R : State := ⟨(∫ ω, ψ ω ∂P).toNNReal • Local16.meanMeasure P Z,inferInstance⟩
  refine SHEClosed.Actual.Tight.Series.measure_order_test (μ:=L) (ν:=R) ?_
  intro q hq
  change (∫ t, q t ∂Local16.meanMeasure (tilt P ψ) G) ≤
    ∫ t, q t ∂((∫ ω, ψ ω ∂P).toNNReal • Local16.meanMeasure P Z)
  rw [hG.weighted w (Test.bcf q hq),integral_smul_nnreal_measure,
    NNReal.smul_def,Real.coe_toNNReal _ (integral_nonneg w.nn),smul_eq_mul,
    hZ.integral (Test.bcf q hq),mul_comm (∫ ω, ψ ω ∂P)]
  exact h q hq

theorem spatial_borel (hG : Reads P G) (hZ : Reads P Z) (w : Weight ψ)
    (h : ∀ q : ℝ →ᵇ ℝ, (∀ t, 0 ≤ q t) →
      (∫ ω, obs q (G ω) * ψ ω ∂P) ≤ (∫ ω, obs q (Z ω) ∂P) * ∫ ω, ψ ω ∂P)
    (hg : Test g B) :
    (∫ ω, obs g (G ω) * ψ ω ∂P) ≤ (∫ ω, obs g (Z ω) ∂P) * ∫ ω, ψ ω ∂P := by
  let := hZ.finite
  let R : State := ⟨(∫ ω, ψ ω ∂P).toNNReal • Local16.meanMeasure P Z,inferInstance⟩
  have ht := integral_mono_measure (spatial_order hG hZ w h)
    (ae_of_all _ hg.nonneg) (hg.int R)
  change (∫ x, g x ∂Local16.meanMeasure (tilt P ψ) G) ≤
    ∫ x, g x ∂((∫ ω, ψ ω ∂P).toNNReal • Local16.meanMeasure P Z) at ht
  rw [hG.weighted w hg,integral_smul_nnreal_measure,NNReal.smul_def,
    Real.coe_toNNReal _ (integral_nonneg w.nn),smul_eq_mul,hZ.integral hg,mul_comm (∫ ω, ψ ω ∂P)] at ht
  exact ht

variable {X U : Paths.Process Ω} {T : ℝ≥0} {μ : State}

theorem heat_reads (h : Local18.HeatLaw P μ X) (ht : 0 < T) : Reads P (X T) :=
  ⟨(h T ht).1,fun {_ _} hf => (Local18.borel_mean h ht hf.measurable hf.nonneg hf.bound).1⟩

theorem gap_obs (ho : ∀ᵐ ω ∂P, ∀ t, (U t ω).toMeasure ≤ (X t ω).toMeasure)
    (T : ℝ≥0) (hg : Test g B) :
    (fun ω => obs g (Local16.gapState X U T ω)) =ᵐ[P]
      fun ω => obs g (X T ω) - obs g (U T ω) := by
  filter_upwards [ho] with ω hω
  have e : (Local16.gapState X U T ω).toMeasure + (U T ω).toMeasure = (X T ω).toMeasure :=
    Measure.sub_add_cancel_of_le (hω T)
  apply eq_sub_iff_add_eq.mpr
  unfold obs
  rw [← integral_add_measure (hg.int _) (hg.int _),e]

theorem gap_reads
    {F : Filtration ℝ≥0 m} [F.IsComplete P]
    (ha : Adapted F X) (hb : Adapted F U)
    (ho : ∀ᵐ ω ∂P, ∀ t, (U t ω).toMeasure ≤ (X t ω).toMeasure)
    (hx : Reads P (X T)) (hy : Reads P (U T)) :
    Reads P (Local16.gapState X U T) := by
  refine ⟨(Local16.gap_adapted ha hb ho T).mono (F.le T) le_rfl,?_⟩
  intro f L hf
  exact ((hx.int hf).sub (hy.int hf)).congr (gap_obs ho T hf).symm

end Unified.Laplace30.DualOrder
