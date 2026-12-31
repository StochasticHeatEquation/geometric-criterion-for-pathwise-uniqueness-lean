import TriHeatFinite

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

variable {L : ℝ} {z : Plane}

def decay (L : ℝ) (z q : Plane) := Real.exp (-L * (z.1 - q.1))
def row (L : ℝ) (z q : Plane) := decay L z q * convolutionKernel z.1 z.2 q

theorem decay_le (hL : 0 ≤ L) {z q : Plane} (h : q.1 ≤ z.1) : decay L z q ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (sub_nonneg.mpr h))

theorem row_mem (hL : 0 ≤ L) (hz : 0 ≤ z.1) : MemLp (row L z) 2 volume := by
  refine (HeatContinuity.kernel_L2 hz z.2).mono (Measurable.aestronglyMeasurable
    ((show Measurable (decay L z) by unfold decay; fun_prop).mul
      (measurable_convolutionKernel _ _))) ?_
  filter_upwards with q
  rw [row,norm_mul,Real.norm_of_nonneg (show 0 ≤ decay L z q from (Real.exp_pos _).le)]
  by_cases h : q.1 ≤ z.1
  · exact mul_le_of_le_one_left (norm_nonneg (convolutionKernel z.1 z.2 q)) (decay_le hL h)
  simp [convolutionKernel,not_lt.mpr (le_of_not_ge h)]

def probe (hL : 0 ≤ L) (hz : 0 ≤ z.1) : Conv.Space := (row_mem hL hz).toLp _

theorem tail_exp (L r t : ℝ) (hrt : r ≤ t) :
    L * (∫ s in Ioo r t, Real.exp (-L * (t-s))) = 1 - Real.exp (-L * (t-r)) := by
  have hd (s : ℝ) : HasDerivAt (fun u ↦ Real.exp (-L * (t-u)))
      (L * Real.exp (-L * (t-s))) s := by
    convert ((((hasDerivAt_id' s).const_sub t).const_mul (-L)).exp) using 1
    ring
  rw [← integral_const_mul,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hrt,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

theorem pair_atom (hL : 0 ≤ L) (hz : 0 ≤ z.1) (ht : z.1 ≤ (S:ℝ))
    (r : ℝ≥0) (y : ℝ) :
    L * ⟪probe hL hz, Conv.atom S r y⟫ =
      (1 - decay L z (r,y)) * heatKernel (z.1-r) (z.2-y) := by
  let f := fun q : Plane => if (r:ℝ) < q.1 ∧ q.1 < (S:ℝ) then
    heatKernel (q.1-r) (y-q.2) else 0
  have hf : MemLp f 2 volume :=
    (Lp.memLp (Conv.atom S r y)).ae_eq (Conv.atom_ae S r y)
  have hi : Integrable (fun q => row L z q * f q) volume := (row_mem hL hz).integrable_mul hf
  have he : ⟪probe hL hz,Conv.atom S r y⟫ =
      ∫ q, row L z q * f q := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(row_mem hL hz).coeFn_toLp,Conv.atom_ae S r y] with q hp hq
    rw [Real.inner_apply,probe,hp,hq]
  rw [he,Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.volume_eq_prod ℝ ℝ] at hi
  have h1 : (∫ q, row L z q * f q ∂(volume.prod volume)) =
      ∫ s in Ioo (r:ℝ) z.1, Real.exp (-L * (z.1-s)) * heatKernel (z.1-r) (z.2-y) := by
    rw [integral_prod _ hi,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hs : s ∈ Ioo (r:ℝ) z.1
    · rw [indicator_of_mem hs]
      have ht' : (r:ℝ) < s ∧ s < (S:ℝ) := ⟨hs.1,hs.2.trans_le ht⟩
      have h0 : 0 < s ∧ s < z.1 := ⟨r.val_nonneg.trans_lt hs.1,hs.2⟩
      simp only [row,decay,convolutionKernel,h0,f,ht',and_self,ite_true,mul_assoc,integral_const_mul]
      have eq (u : ℝ) : heatKernel (s-r) (y-u) = heatKernel (s-r) (u-y) := by
        rw [← neg_sub u y,heatKernel_neg]
      simp_rw [eq]
      rw [integral_heatKernel_mul_heatKernel (sub_pos.mpr hs.2) (sub_pos.mpr hs.1),
        sub_add_sub_cancel]
    rw [indicator_of_notMem hs]
    have h0 (u : ℝ) : row L z (s,u) * f (s,u) = 0 := by
      simp only [row,convolutionKernel,f]
      split_ifs with a b <;> try simp only [mul_zero,zero_mul]
      exact (hs ⟨b.1,a.2⟩).elim
    exact integral_eq_zero_of_ae (ae_of_all _ h0)
  rw [h1,integral_mul_const,← mul_assoc]
  by_cases hr : (r:ℝ) ≤ z.1
  · rw [tail_exp _ _ _ hr]; rfl
  simp [heatKernel,not_lt.mpr (le_of_not_ge hr)]

theorem probe_field (hL : 0 ≤ L) (hz : 0 ≤ z.1) (ht : z.1 ≤ (S:ℝ))
    (u : Conv.Space) {w : Plane → ℝ} (he : w =ᵐ[Clock.spaceTime S] ⇑u) :
    ⟪probe hL hz,u⟫ =
      ∫ q, decay L z q * heatKernel (z.1-q.1) (z.2-q.2) * w q ∂Clock.spaceTime S := by
  rw [L2.inner_def]
  have eq : (∫ q, ⟪probe hL hz q,u q⟫) = ∫ q, row L z q * u q := by
    apply integral_congr_ae
    filter_upwards [(row_mem hL hz).coeFn_toLp] with q hq
    rw [Real.inner_apply,probe,hq]
  rw [eq,ClockRoot.strip_eq]
  rw [ClockRoot.strip_eq] at he
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=ClockRoot.strip S) (fun q hq => by
    have hn : ¬(0 < q.1 ∧ q.1 < z.1) := fun h => hq ⟨⟨h.1,h.2.trans_le ht⟩,trivial⟩
    simp [row,convolutionKernel,hn])]
  apply integral_congr_ae
  filter_upwards [he,ae_restrict_mem (show MeasurableSet (ClockRoot.strip S) from
    measurableSet_Ioo.prod MeasurableSet.univ)] with q heq hq
  rw [heq,row,convolutionKernel]
  split
  · rfl
  rename_i h
  have hn : ¬ (0 < z.1 - q.1) := fun h' => h ⟨hq.1.1,sub_pos.mp h'⟩
  simp [heatKernel,hn]

end SHEUnified.TriHeat.JumpBand
end
