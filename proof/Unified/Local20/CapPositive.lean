import Unified.Local20.CapNegative
import Unified.LipEnergy

/-! Localize the scalar cost by the solution's own square clock.
No mean bound on that clock, start or source is used. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Cap
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open scoped Classical
open Couple.Lip (norm_energy energy_bound slice_meas)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {k : Cut}
    {κ : Type*} [Countable κ] {d : HilbertBasis κ ℝ Conv.Space}
    {b : Ω → Field} {B R : ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {W : Ω → Conv.Space} {Z : ℝ≥0 → Ω → Conv.Space}

theorem unit_slab : slab = Clock.spaceTime 1 := by
  rw [slab_eq,Clock.spaceTime,NNReal.coe_one]

abbrev view (H : ℝ≥0 → Ω → ℝ → ℝ) : Ω → Field := Couple.Lip.slice H

omit m in
theorem read_view (H : ℝ≥0 → Ω → ℝ → ℝ) : readField (view H) = H := by
  funext s ω y
  simp [readField,view,Couple.Lip.slice]

omit [F.IsComplete P] in
theorem stopped_mean (p : PredictableField F H) (n : ℕ) :
    (∫⁻ ω, eLpNorm (view (stopField (energyStop H n) H) ω) 2 slab ∂P) < ∞ := by
  have hb (ω : Ω) : eLpNorm (view (stopField (energyStop H n) H) ω) 2 slab ≤
      (n : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    rw [unit_slab,view,norm_energy (p.stopField (p.isStoppingTime_energyStop n))]
    exact ENNReal.rpow_le_rpow (energy_bound _ _ _ _) (by norm_num)
  apply lt_of_le_of_lt (lintegral_mono hb)
  rw [lintegral_const,measure_univ,mul_one]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by finiteness)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem exhaust (p : PredictableField F H) (hf : ∀ᵐ ω ∂P, MemLp (view H ω) 2 slab)
    (h : ∀ n, Positive P (view (stopField (energyStop H n) H))) :
    Positive P (view H) := by
  filter_upwards [hf,ae_all_iff.mpr h] with ω hw hn
  have he := hw.eLpNorm_lt_top
  rw [unit_slab,view,norm_energy p] at he
  have ht : pathEnergy H 1 ω ≠ ∞ := by
    intro hh
    rw [hh, ENNReal.top_rpow_of_pos (by norm_num)] at he
    exact lt_irrefl _ he
  obtain ⟨n,hlt⟩ := ENNReal.exists_nat_gt ht
  have hs : ((1:ℝ≥0) : WithTop ℝ≥0) ≤ energyStop H n ω := by
    rw [← not_lt,energyStop_lt_iff]
    rintro ⟨s,hst,hl⟩
    exact hlt.not_ge (hl.le.trans (pathEnergy_mono _ _ hst.le))
  filter_upwards [hn n,slab_interior] with y hy hy'
  have h1 := Real.toNNReal_pos.mpr hy'.1
  have h2 : (y.1.toNNReal : WithTop ℝ≥0) ≤ energyStop H n ω :=
    (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr (by simpa using hy'.2.le))).trans hs
  simpa only [view,Couple.Lip.slice,stopField,ite_eq_left (And.intro h1 h2)] using hy

theorem positive (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hb : Coefficient P B b) (hs : Supported P R b) (pb : Tail.Pred F (readField b))
    (p : PredictableField F H) (hf : ∀ᵐ ω ∂P, MemLp (view H ω) 2 slab)
    (hw : ∀ᵐ ω ∂P, Input (W ω))
    (j : Tail.Jump d D (rawDriver (linearInput b (view H))) 0 1 (band k) Z)
    (u : ∀ᵐ ω ∂P, (W ω + (Z 1 ω - potential a k.hi (linearInput b (view H) ω)) :
        Conv.Space) =ᵐ[slab] view H ω) : Positive P (view H) := by
  let c := tail a k.lo * B + 1
  have hr := tail_nonneg a k.pos
  have hc : 0 < c := add_pos_of_nonneg_of_pos (mul_nonneg hr hB) zero_lt_one
  let X := view H
  let g := linearInput b X
  have px : Tail.Pred F (readField X) := by rw [show X = view H from rfl,read_view]; exact p
  have pg : Tail.Pred F (readField g) := linear_pred pb px
  have hx (ω : Ω) : Measurable (X ω) := slice_meas (show Tail.Pred F H from p) ω
  have hg : ∀ᵐ ω ∂P, Measurable (g ω) ∧ Integrable (g ω) slab := by
    filter_upwards [hb.meas,hb.bound,hs,hf] with ω hm hbb hss hi
    exact ⟨hm.mul (hx ω),(compact_mem hm hbb hss).integrable_mul hi⟩
  apply exhaust p hf
  intro n
  let τ := energyStop H n
  let Y := view (stopField τ H)
  have py := p.stopField (p.isStoppingTime_energyStop n)
  have hy (ω : Ω) : Measurable (Y ω) :=
    slice_meas (show Tail.Pred F (stopField τ H) from py) ω
  have hclip (ω : Ω) (z : Plane) : Y ω z = if Before (τ ω) z then X ω z else 0 := by
    simp only [Y,X,view,Couple.Lip.slice,stopField,Before]
  have hi : ∀ᵐ ω ∂P, Measurable (b ω * Y ω) ∧ Integrable (b ω * Y ω) slab := by
    filter_upwards [hb.meas,hg] with ω hm h
    refine ⟨hm.mul (hy ω),h.2.mono (hm.mul (hy ω)).aestronglyMeasurable ?_⟩
    filter_upwards with z
    simp only [Pi.mul_apply,g,linearInput,hclip]
    split <;> simp
    positivity
  let v := fun w => fee c (linearInput b Y w)
  have pp : Tail.Pred F (readField Y) := by
    rw [show Y = view (stopField τ H) from rfl,read_view]
    exact py
  have pv : Tail.Pred F (readField v) := fee_pred c (linear_pred pb pp)
  have hv : ∀ᵐ ω ∂P, Measurable (v ω) ∧ Integrable (v ω) slab :=
    hi.mono fun _ h => ⟨fee_meas _ h.1,fee_int hc.le h.1 h.2⟩
  let I := D.value (slice k v) 1
  have hI : Integrable I P ∧ (∫ ω, I ω ∂P) = 0 :=
    literal_center D k pv hv (fee_clock (a := a) hc.le hB hR hb hs
      (ae_of_all _ hy) (stopped_mean p n))
  have ha : ∀ᵐ ω ∂P, 0 ≤ I ω ∧ (I ω = 0 → ∀ᵐ y ∂slab, 0 ≤ Y ω y) := by
    filter_upwards [D.sigmaFinite_ae,hb.bound,hw,hg,hi,u,vector pg hg j,
      (literal D k pg hg).2,(literal D k pv hv).2] with ω hσ hbb hW hgw hiw he hz hG hV
    have hbound : ∀ᵐ y ∂slab, 0 ≤ b ω y ∧ tail a k.lo * b ω y ≤ c := by
      filter_upwards [hbb] with y hy'
      exact ⟨hy'.1,(mul_le_mul_of_nonneg_left hy'.2 hr).trans
        (le_add_of_nonneg_right zero_le_one)⟩
    rw [hz] at he
    unfold I
    rw [hV.2]
    exact sample (t := τ ω) hc hW hbound (hy ω)
      (fun y h => (hclip ω y).trans (ite_eq_left h))
      (fun y h => (hclip ω y).trans (ite_eq_right h))
      hiw.1 hiw.2 hgw.1 hgw.2 hG.1 hV.1 he
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (ha.mono fun _ h => h.1) hI.1).mp hI.2
  filter_upwards [ha,hzero] with ω h hw' using h.2 hw'

end Unified.Local20.Cap
