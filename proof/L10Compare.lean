import L10Solve
import L10Sources

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open Group02.RegDensity ClockRoot
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
noncomputable section
namespace SHEUnified.TriHeat.JumpBand
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {M ε : ℝ}
    {S : ℝ≥0} {k : ℕ} {f g c : ScalarField Ω} {η K : ℝ} {ν : FiniteMeasure ℝ}
    {H : Input Ω} {J : ℝ≥0 → Ω → Conv.Space}

variable {z : Plane} {L : ℝ}

def kernel (z p : Plane) := heatKernel (z.1 - p.1) (z.2 - p.2)
def dampKernel (L : ℝ) (z p : Plane) := decay L z p * kernel z p

theorem row_strip (L : ℝ) (z : Plane) (S : ℝ≥0) :
    row L z =ᵐ[Clock.spaceTime S] dampKernel L z := by
  filter_upwards [strip_time S] with p hp
  rw [row,convolutionKernel,dampKernel,kernel]
  split
  · rfl
  rename_i h
  have hn : ¬ (0 < z.1 - p.1) := fun h' => h ⟨hp.1,sub_pos.mp h'⟩
  simp [heatKernel,hn]

theorem damp_mem (hL : 0 ≤ L) (hz : 0 ≤ z.1) (S : ℝ≥0) :
    MemLp (dampKernel L z) 2 (Clock.spaceTime S) :=
  ((row_mem hL hz).mono_measure (LinearInputs16.time_le S)).ae_eq (row_strip L z S)

theorem kernel_mem (hz : 0 ≤ z.1) (S : ℝ≥0) :
    MemLp (kernel z) 2 (Clock.spaceTime S) := by
  have e : dampKernel 0 z = kernel z := by funext p; simp [dampKernel,decay]
  rw [← e]
  exact damp_mem (le_refl 0) hz S

theorem drift_formula (L : ℝ) (f : ScalarField Ω) (ω : Ω)
    (hz : 0 < z.1 ∧ z.1 ≤ (S:ℝ)) :
    Group16Stop.drift freeHeat (scalar Ω L) f ω z =
      ∫ q, kernel z q * (L * slice f ω q) ∂Clock.spaceTime S := by
  let w : Plane → ℝ := fun q => kernel z q * (L * slice f ω q)
  have hA : (∫ q, w q ∂Clock.spaceTime S) = ∫ q, w q ∂Clock.spaceTime z.1.toNNReal := by
    rw [← ClockRoot.restrict_lt (show z.1.toNNReal ≤ S by
      simpa using Real.toNNReal_mono hz.2)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    have hn : ¬ q.1 < z.1 := by simpa [Real.coe_toNNReal _ hz.1.le] using hq
    simp [w,kernel,heatKernel,hn]
  refine Eq.trans ?_ hA.symm
  apply integral_congr_ae
  filter_upwards [freeRows.read z hz.1] with q hq
  rw [← hq]
  rfl

theorem down_point {a b x q : ℝ} (hL : 0 ≤ L) (hb : q*b ≤ L) (ha : 0 ≤ a)
    (ht : 0 ≤ a → a ≤ 1 ∨ x = 0) (hx : 0 ≤ x) (y : ℝ) :
    q * (a*x*(b*max y 0)) - L * (a*x*y) ≤ x * (L * max (-y) 0) := by
  rcases ht ha with h|rfl
  · rcases le_total y 0 with hy|hy
    · rw [max_eq_right hy,max_eq_left (neg_nonneg.mpr hy)]
      calc
        _ = a * (x * (L * -y)) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by have := neg_nonneg.mpr hy; positivity) h
    rw [max_eq_left hy,max_eq_right (neg_nonpos.mpr hy)]
    calc
      _ = (a*x*y)*(q*b-L) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hb)
      _ = _ := by ring
  simp

theorem down_le (hL : 0 ≤ L) {q : ℝ} (hb : ∀ s ω y, q*c s ω y ≤ L)
    {ω : Ω} (hf : MemLp (slice f ω) 2 (Clock.spaceTime S))
    (hg : MemLp (slice (c * up f) ω) 2 (Clock.spaceTime S))
    (hz : 0 < z.1 ∧ z.1 ≤ (S:ℝ))
    (hh : -slice f ω z ≤ q * (∫ p, dampKernel L z p * slice (c*up f) ω p ∂Clock.spaceTime S) -
      L * (∫ p, dampKernel L z p * slice f ω p ∂Clock.spaceTime S)) :
    slice (down f) ω z ≤ Group16Stop.drift freeHeat (scalar Ω L) (down f) ω z := by
  have hd : MemLp (slice (down f) ω) 2 (Clock.spaceTime S) := by
    have he : slice (down f) ω = fun p => max (-slice f ω p) 0 := rfl
    rw [he]
    exact hf.neg.sup (MemLp.zero)
  have h1 : Integrable (fun p => dampKernel L z p * slice f ω p) (Clock.spaceTime S) :=
    (damp_mem hL hz.1.le S).integrable_mul hf
  have h2 : Integrable (fun p => dampKernel L z p * slice (c*up f) ω p) (Clock.spaceTime S) :=
    (damp_mem hL hz.1.le S).integrable_mul hg
  have h3 : Integrable (fun p => kernel z p * (L * slice (down f) ω p)) (Clock.spaceTime S) :=
    (kernel_mem hz.1.le S).integrable_mul (hd.const_mul L)
  rw [drift_formula L _ _ hz]
  refine max_le (hh.trans ?_) (integral_nonneg fun p => mul_nonneg (heatKernel_nonneg _ _)
    (mul_nonneg hL (le_max_right _ _)))
  rw [← integral_const_mul,← integral_const_mul,← integral_sub (h2.const_mul q) (h1.const_mul L)]
  apply integral_mono (Integrable.sub (h2.const_mul q) (h1.const_mul L)) h3
  intro p
  refine down_point (a:=decay L z p) (x:=kernel z p) hL (hb p.1.toNNReal ω p.2)
    (Real.exp_pos _).le (fun _ => ?_) (heatKernel_nonneg _ _) (slice f ω p)
  by_cases h : p.1 ≤ z.1
  · exact .inl (decay_le hL h)
  exact .inr (by simp [kernel,heatKernel,not_lt.mpr (le_of_not_ge h)])

theorem down_vanish (hf : PredictableField F f) (hL : 0 ≤ L) (ω : Ω)
    (hm : MemLp (slice f ω) 2 (Clock.spaceTime S))
    (he : ∀ᵐ z ∂Clock.spaceTime S, slice (down f) ω z ≤
      Group16Stop.drift freeHeat (scalar Ω L) (down f) ω z) :
    ∀ᵐ z ∂Clock.spaceTime S, 0 ≤ slice f ω z := by
  let r := 2*L+1
  have hr : 0 < r := by unfold r; positivity
  have hd : MemLp (slice (down f) ω) 2 (Clock.spaceTime S) := by
    have e : slice (down f) ω = fun p => max (-slice f ω p) 0 := rfl
    rw [e]
    exact hm.neg.sup MemLp.zero
  have hb := drift_bound freeHeat (scalar_mul F L) (pred_down hf) ω hr S
  have hi : LinearInputs16.cost S r (slice (down f) ω) ≤
      LinearInputs16.cost S r (Group16Stop.drift freeHeat (scalar Ω L) (down f) ω) := by
    rw [cost_eq,cost_eq]
    apply lintegral_mono_ae
    filter_upwards [he] with p hp
    have hn : 0 ≤ slice (down f) ω p := le_max_right _ _
    simp only [Real.eNorm_eq_ofReal_abs,abs_of_nonneg hn,abs_of_nonneg (hn.trans hp)]
    exact mul_le_mul_right (pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal hp) _) _
  have hl : ENNReal.ofReal (2 * |L| / r) ^ 2 < 1 := by
    apply pow_lt_one₀ (by positivity)
    · rw [ENNReal.ofReal_lt_one,abs_of_nonneg hL,div_lt_iff₀ hr]
      unfold r
      linarith
    · norm_num
  have hz : LinearInputs16.cost S r (slice (down f) ω) = 0 := by
    by_contra hn
    have hx := ENNReal.mul_lt_mul_left hn (cost_finite hd hr) hl
    rw [one_mul] at hx
    exact (lt_irrefl _) ((hi.trans hb).trans_lt hx)
  have h0 := (cost_lower S (slice (down f) ω) hr).trans_eq (by rw [hz,mul_zero])
  have hm' := (Couple.Lip.slice_meas (H:=down f) (pred_down hf) ω).eNorm.pow_const (2:ℕ)
  filter_upwards [(lintegral_eq_zero_iff hm').mp (nonpos_iff_eq_zero.mp h0)] with z hz'
  have hv : slice (down f) ω z = 0 := by simpa using hz'
  exact neg_nonpos.mp ((le_max_left (-slice f ω z) 0).trans_eq hv)

end SHEUnified.TriHeat.JumpBand
end
