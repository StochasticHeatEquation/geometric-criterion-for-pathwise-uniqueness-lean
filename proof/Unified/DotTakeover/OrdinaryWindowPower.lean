import Unified.DotTakeover.TruncatedSpectralWeight
import Unified.DotTakeover.OrdinaryWindowCoupling
import ResidualClock

noncomputable section
open MeasureTheory Set Filter SheTheorem Unified Unified.Local16 CriticalGeometry
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowPower
open TruncatedSpectral
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
abbrev FM := FiniteMeasure ℝ

def obs (s k x : ℝ) (ν : FM) := s^(-k)*HeatStart.evolve ν s x
def weight (s k x : ℝ) (ν : FM) :=
  (s^(-k)*HeatStart.evolve ν (128*s) x)^(1/4:ℝ) *
  (1+obs s k x ν)^(-8:ℝ)

theorem weight_nonneg (s k x : ℝ) (hs : 0 < s) (ν : FM) : 0 ≤ weight s k x ν := by
  unfold weight obs
  exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity)
    (HeatStart.nonneg _ _ _)) _) (Real.rpow_nonneg (by linarith [mul_nonneg (Real.rpow_nonneg hs.le (-k)) (HeatStart.nonneg ν s x)]) _)

theorem window_weight {s c C k x : ℝ} (hs : 0 < s) (hc : 0 < c) (hC : c ≤ C) (ν : FM)
    (h : obs s k x ν ∈ Icc c C) :
    (c/Real.sqrt 128)^(1/4:ℝ)*(1+C)^(-8:ℝ) ≤ weight s k x ν := by
  have h128 : 0 < 128*s := by positivity
  have q : HeatStart.evolve ν s x ≤ Real.sqrt 128*HeatStart.evolve ν (128*s) x := by
    unfold HeatStart.evolve
    rw [← integral_const_mul]
    refine integral_mono (HeatStart.slice_integrable ν hs x) ((HeatStart.slice_integrable ν h128 x).const_mul _) ?_
    intro y
    have a := kernelCompare hs (show s ≤ 128*s by linarith) (x-y)
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (128:ℝ)),mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hs).ne'] at a
    exact a
  have q' := mul_le_mul_of_nonneg_left q (Real.rpow_nonneg hs.le (-k))
  have d : c/Real.sqrt 128 ≤ s^(-k)*HeatStart.evolve ν (128*s) x := by
    apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 128)).mpr
    exact h.1.trans (q'.trans_eq (by ring))
  unfold weight
  apply mul_le_mul
  · exact Real.rpow_le_rpow (by positivity) d (by norm_num)
  · exact Real.rpow_le_rpow_of_nonpos (by linarith [h.1,hc]) (by linarith [h.2]) (by norm_num)
  · exact Real.rpow_nonneg (by linarith [hc,hC] : 0 ≤ 1+C) _
  · exact Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (HeatStart.nonneg _ _ _)) _

section law
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Paths.Process Ω} {μ : FM} {k γ C c : ℝ}

/-- Integrated deterministic restart instance of the original spectral semigroup
bound on the physical weight, using the exact zoom coordinates. -/
def RestartWeight (P : Measure Ω) (X : Paths.Process Ω) (k ρ A : ℝ) : Prop :=
  ∀ H s t x : ℝ, 0 < s → s ≤ t → t ≤ H →
    Integrable (fun w => weight s k x (X (H-s).toNNReal w)) P ∧
    (∫ w, weight s k x (X (H-s).toNNReal w) ∂P) ≤
      A*(s/t)^ρ*(∫ w, weight t k x (X (H-t).toNNReal w) ∂P)

theorem probability_from_weight {s : ℝ} (hs : 0 < s) (hc : 0 < c) (hC : c ≤ C)
    (mX : Measurable (X v)) (x : ℝ)
    (iw : Integrable (fun w => weight s k x (X v w)) P) :
    P.real {w | obs s k x (X v w) ∈ Icc c C} ≤
      (∫ w, weight s k x (X v w) ∂P) /
        ((c/Real.sqrt 128)^(1/4:ℝ)*(1+C)^(-8:ℝ)) := by
  let E := {w | obs s k x (X v w) ∈ Icc c C}
  let z := (c/Real.sqrt 128)^(1/4:ℝ)*(1+C)^(-8:ℝ)
  have hCp : 0 < C := hc.trans_le hC
  have hz : 0 < z := by dsimp [z]; positivity
  have me : MeasurableSet E := measurableSet_Icc.preimage
    ((ClosedWindow.heat_fixed_center s x hs).measurable.comp mX |>.const_mul _)
  have hi := integral_mono ((integrable_const z).indicator me) iw (fun w => by
    by_cases hw : w ∈ E
    · rw [indicator_of_mem hw]; exact window_weight hs hc hC _ hw
    rw [indicator_of_notMem hw]; exact weight_nonneg _ _ _ hs _)
  rw [integral_indicator me,setIntegral_const,smul_eq_mul,mul_comm] at hi
  exact (le_div_iff₀ hz).mpr (by simpa only [mul_comm] using hi)

theorem high_mean_bound {D d Cw : ℝ} (hD : 0 ≤ D) (hd : 0 < d) (hg : γ < 1)
    (hk : 0 ≤ k) (hCw : 0 < Cw) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Paths.Process Ω) (μ : FM), HalfDrop P X μ k γ D d → ∀ (s : ℝ) (v : ℝ≥0) (x : ℝ), 0 < s →
      let H := (v:ℝ)+s
      let b := s/H
      b ≤ 1/2 → 1/b ≤ heatRead H k H x μ →
      P.real {w | obs s k x (X v w) ∈ Icc c Cw} ≤ A*b^2 := by
  obtain ⟨B,hB,hpow⟩ := exp_poly hd (sub_pos.mpr hg)
  let A := max (D*B) ((2*Cw)^2)
  refine ⟨A,le_trans (sq_nonneg _) (le_max_right _ _),?_⟩
  intro Ω m P inst X μ bridge s v x hs H b hb hhigh
  have hH : 0 < H := by dsimp [H]; positivity
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := by linarith
  have hz : 0 < heatRead H k H x μ := (show 0 < 1/b by positivity).trans_le hhigh
  by_cases small : 2*Cw ≤ 1/b
  · have hsub : {w | obs s k x (X v w) ∈ Icc c Cw} ⊆
        {w | heatRead H k (H-v) x (X v w) ≤ heatRead H k H x μ / 2} := by
      intro w hw
      have hh : H-(v:ℝ) = s := by dsimp [H]; ring
      change heatRead H k (H-v) x (X v w) ≤ heatRead H k H x μ / 2
      rw [show heatRead H k (H-v) x (X v w) = H^(-k)*HeatStart.evolve (X v w) s x by simp [heatRead,hh]]
      have hscale : H^(-k) ≤ s^(-k) := Real.rpow_le_rpow_of_nonpos hs (by dsimp [H]; linarith [v.coe_nonneg]) (by linarith)
      have hE := mul_le_mul_of_nonneg_right hscale (HeatStart.nonneg (X v w) s x)
      change obs s k x (X v w) ∈ Icc c Cw at hw
      unfold obs at hw
      linarith only [hE,hw.2,small,hhigh]
    have hprob := (measureReal_mono hsub).trans (bridge H hH v (by dsimp [H]; linarith) x)
    have hinv : (1+heatRead H k H x μ)^(-32:ℝ) ≤ b^2 := by
      calc _ ≤ (1/b)^(-32:ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hhigh]) (by norm_num)
           _ = b^(32:ℝ) := by rw [one_div,Real.inv_rpow hbpos.le,Real.rpow_neg hbpos.le,inv_inv]
           _ ≤ b^(2:ℝ) := Real.rpow_le_rpow_of_exponent_ge hbpos hb1 (by norm_num)
           _ = b^2 := by norm_num
    calc _ ≤ D*Real.exp (-d*(heatRead H k H x μ)^(1-γ)) := hprob
         _ ≤ D*(B*(1+heatRead H k H x μ)^(-32:ℝ)) := mul_le_mul_of_nonneg_left (hpow _ hz.le) hD
         _ ≤ A*b^2 := by
           rw [← mul_assoc]
           have hDB : 0 ≤ D*B := mul_nonneg hD (zero_le_one.trans hB)
           exact mul_le_mul (show D*B ≤ A from le_max_left _ _) hinv (Real.rpow_nonneg (by linarith [hz] : 0 ≤ 1+heatRead H k H x μ) _) (hDB.trans (le_max_left _ _))
  · have hq : 1 ≤ 2*Cw*b := by
      have hq := (div_lt_iff₀ hbpos).mp (lt_of_not_ge small)
      linarith
    calc _ ≤ 1 := measureReal_le_one
         _ ≤ (2*Cw*b)^2 := one_le_pow₀ hq
         _ ≤ A*b^2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
end law

end Unified.DotTakeover.OrdinaryWindowPower
#print axioms Unified.DotTakeover.OrdinaryWindowPower.window_weight
#print axioms Unified.DotTakeover.OrdinaryWindowPower.probability_from_weight
#print axioms Unified.DotTakeover.OrdinaryWindowPower.high_mean_bound
