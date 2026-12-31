import Unified.DotTakeover.RegDensityInput

/- A contraction acts on the same Hilbert stochastic integral. The two scalar
   comparison lemmas take the constant time T. No independent copy is introduced. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Conditional (Scheme outside measurable_outside)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology Unified.Conv
namespace Group02.RegDensity
set_option maxHeartbeats 800000

open ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T B : ℝ≥0} {μ : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d : ClockRoot.Driver P F a} {c : Scheme a}

abbrev Operator := Conv.Space →L[ℝ] Conv.Space

def small (T : ℝ≥0) (A : Operator) (r : ℝ) (ε : ℝ≥0∞) :=
  (∀ x, ‖A x‖ₑ ≤ ‖x‖ₑ) ∧
  ∀ t : ℝ≥0, t ≤ T → ∀ x, |x| ≤ r → ‖A (Conv.atom T t x)‖ₑ ≤ ε

def project (A : Operator) (H : ℝ≥0 → Ω → ℝ → Conv.Space) (s : ℝ≥0) (ω : Ω) (x : ℝ) :=
  A (H s ω x)

variable {H : ℝ≥0 → Ω → ℝ → Conv.Space} {N : ℝ≥0 → Ω → Conv.Space}

theorem projected_moment (ha : 0 < a) (hp : Tail.Pred F H)
    (hf : ∀ᵐ ω ∂P, Tail.clock a 0 T H ω ≠ ∞)
    (j : d.Integral Conv.basis T H N) (A : Operator) (hc : ∀ x, ‖A x‖ₑ ≤ ‖x‖ₑ) :
    (∫⁻ ω, ‖A (N T ω)‖ₑ ∂P) ≤
      factor a * ∫⁻ ω, Tail.clock a 0 T (project A H) ω ^ (1/a:ℝ) ∂P := by
  have hk : Tail.Pred F (project A H) := A.continuous.measurable.comp hp
  have hfin : ∀ᵐ ω ∂P, Tail.clock a 0 T (project A H) ω ≠ ∞ := by
    filter_upwards [hf] with ω hw
    refine ne_top_of_le_ne_top hw ?_
    exact lintegral_mono fun s => lintegral_mono fun y => ENNReal.rpow_le_rpow (hc _) ha.le
  obtain ⟨J,j'⟩ := realize d hk hfin
  have he : Restrict.Agree T T (fun _ : Ω => T) A (ContinuousLinearMap.id ℝ Conv.Space)
      H (project A H) := fun _ _ _ _ _ _ => rfl
  have hr : Restrict.ReadsAt P T T (fun _ => T) A (ContinuousLinearMap.id ℝ Conv.Space) N J := by
    cases d with
    | white W =>
      obtain ⟨_,_,j⟩ := j
      obtain ⟨_,_,j'⟩ := j'
      exact Restrict.walsh_read (isStoppingTime_const F T) he j j'
    | marked D => exact Restrict.jump_read he hp hf hk hfin j j'
  refine le_trans (lintegral_mono_ae ?_) (first_moment hk j')
  filter_upwards [hr] with ω hw
  exact (congrArg (fun x : Conv.Space => ‖x‖ₑ) (hw le_rfl)).le

def cost (T : ℕ) (A : Operator) (a : ℝ) (v : Paths.Field Ω) (ω : Ω) (z : ℝ × ℝ) :=
  (‖A (Conv.atom T z.1.toNNReal z.2)‖ₑ * read v ω z) ^ a

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem clock_eq (T : ℕ) (A : Operator) (a : ℝ)
    (hv : Paths.PredictableField F.predictable v) (ω : Ω) :
    Tail.clock a 0 T (project A (Conv.integrand T 1 v)) ω =
      ∫⁻ z, cost T A a v ω z ∂Clock.spaceTime T := by
  have hk := (A.continuous.comp (Conv.continuous_atom T)).measurable.eNorm.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hr : Measurable (ClockRoot.read v ω) :=
    (read_meas hv).comp ((measurable_const (a:=ω)).prodMk measurable_id)
  have hm : Measurable (cost T A a v ω) := (hk.mul hr).pow_const a
  rw [Clock.spaceTime,lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro s
  apply lintegral_congr
  intro y
  simp only [project,Conv.integrand,Real.rpow_one,map_smul,← ofReal_norm,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _),
    ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,cost,ClockRoot.read,mul_comm]

omit m in
theorem cost_bound {T : ℕ} {A : Operator} (ha : 0 < a)
    (v : Paths.Field Ω) (ω : Ω) (S : Set (ℝ × ℝ)) (hs : MeasurableSet S)
    {C : ℝ≥0∞} (hc : C ≠ ∞)
    (hb : ∀ z : ℝ × ℝ, z ∈ S → z.1 ∈ Ioc (0:ℝ) ((T:ℝ≥0):ℝ) →
      ‖A (Conv.atom T z.1.toNNReal z.2)‖ₑ ≤ C) :
    (∫⁻ z in S, cost T A a v ω z ∂Clock.spaceTime T) ^ (1/a:ℝ) ≤ C * partRoot T a v S ω := by
  have hd : (∫⁻ z in S, cost T A a v ω z ∂Clock.spaceTime T) ≤
      C ^ a * ∫⁻ z in S, ClockRoot.read v ω z ^ a ∂Clock.spaceTime T := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ha.le hc)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae (strip_ae T)] with z hz ht
    rw [cost,ENNReal.mul_rpow_of_nonneg _ _ ha.le]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (hb z hz ht) ha.le) _
  have he := one_div_pos.mpr ha
  refine (ENNReal.rpow_le_rpow hd he.le).trans_eq ?_
  rw [partRoot,ENNReal.mul_rpow_of_nonneg _ _ he.le,← ENNReal.rpow_mul,
    one_div,mul_inv_cancel₀ ha.ne',ENNReal.rpow_one]

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem split_clock {T : ℕ} {A : Operator} (ha : 1 < a)
    (hv : Paths.PredictableField F.predictable v)
    {r : ℝ} {ε : ℝ≥0∞} (he : ε ≠ ∞) (hA : small T A r ε) (ω : Ω) :
    Tail.clock a 0 T (project A (Conv.integrand T 1 v)) ω ^ (1/a:ℝ) ≤
      heatRadius T * partRoot T a v (outside r) ω + ε * accrued a v ω T ^ (1/a:ℝ) := by
  have ha' := zero_lt_one.trans ha
  have hn := (one_div_pos.mpr ha').le
  rw [clock_eq T A a hv,← lintegral_add_compl _ (measurable_outside r)]
  refine (ENNReal.rpow_add_le_add_rpow _ _ hn ((div_le_one ha').mpr ha.le)).trans
    (add_le_add (cost_bound (T:=T) (A:=A) ha' v ω _ (measurable_outside r)
      (ClockRoot.radius_fin T) (fun _ _ _ => (hA.1 _).trans (atom_bound ..))) ?_)
  refine (cost_bound (T:=T) (A:=A) ha' v ω _ (measurable_outside r).compl he ?_).trans
    (mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) hn) _)
  intro z hz ht
  exact hA.2 _ (Real.toNNReal_le_iff_le_coe.mpr ht.2) _ (not_lt.mp hz)

end Group02.RegDensity
