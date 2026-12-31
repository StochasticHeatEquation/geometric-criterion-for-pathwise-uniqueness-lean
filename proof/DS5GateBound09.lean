import DS5Stable
import Unified.DotTakeover.Zoom.Costs

/- The time and event must be fixed before the retention test.
   The response variables below are evaluated before selection. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ProbabilityTheory
open DS5.Box (choose_tail tailFactor)
open DS5.Moments (cut_tail)
open Unified.DotTakeover.Zoom (flag)

namespace DS5.Gate09
set_option maxHeartbeats 1400000

/-- d is the lower mass cutoff. R controls the upper tail. The auxiliary
    cost is cut at R/e. All constants precede the probability space. -/
structure Limits (q c C D d R e : ℝ) : Prop where
  low : 0 < d
  high : 0 < R
  slope : 0 < e
  mean : 4*d ≤ c
  power : tailFactor q R * C ≤ d
  cost : e*D ≤ d

theorem limits {q c C D : ℝ} (hq : 1 < q) (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ d R e, Limits q c C D d R e := by
  let d := c/4
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨R,hR,h⟩ := choose_tail hq hd hC
  have h1 : 0 < D+1 := by positivity
  refine ⟨d,R,d/(D+1),hd,hR,div_pos hd h1,by unfold d; linarith,h,?_⟩
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ h1).mpr (by nlinarith)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : MeasurableSpace Ω} {q c C D d R e : ℝ} {S B E : Set Ω} {U V : Ω → ℝ}

/-- U is the mass on the active past event, V the nonnegative
    fourth-moment and coordinate cost. Neither is gated by B. -/
structure Budget (P : Measure Ω) (G : MeasurableSpace Ω) (S : Set Ω)
    (q c C D : ℝ) (U V : Ω → ℝ) : Prop where
  nonneg : ∀ᵐ w ∂P, 0 ≤ U w ∧ 0 ≤ V w
  off : ∀ᵐ w ∂P, w ∉ S → U w = 0
  mass : Integrable U P
  power : Integrable (fun w => U w ^ q) P
  cost : Integrable V P
  first : ∀ᵐ w ∂P, w ∈ S → c ≤ P[U | G] w
  upper : ∀ᵐ w ∂P, w ∈ S → P[(fun z => U z ^ q) | G] w ≤ C
  loss : ∀ᵐ w ∂P, w ∈ S → P[V | G] w ≤ D

theorem pointwise (hq : 1 < q) (lim : Limits q c C D d R e)
    (budget : Budget P G S q c C D U V)
    (keep : ∀ᵐ w ∂P, w ∈ S → d ≤ U w → U w ≤ R → V w ≤ R/e → w ∉ E → w ∈ B) :
    U ≤ᵐ[P] (fun _ : Ω => d) + tailFactor q R • (fun w => U w ^ q) +
      e • V + R • (flag B + flag E) := by
  have hr := lim.high
  have he := lim.slope
  have hd := lim.low
  filter_upwards [budget.nonneg,budget.off,keep] with w hw hoff hh
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hp : 0 ≤ tailFactor q R * U w ^ q :=
    mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hw.1 _)
  have hv := mul_nonneg he.le hw.2
  have hb : 0 ≤ flag B w := indicator_nonneg (fun _ _ => zero_le_one) _
  have hx : 0 ≤ flag E w := indicator_nonneg (fun _ _ => zero_le_one) _
  have hn := mul_nonneg hr.le (add_nonneg hb hx)
  by_cases hs : w ∈ S
  · rcases lt_or_ge (U w) d with lo|lo
    · linarith only [lo,hp,hv,hn]
    rcases le_or_gt (U w) R with up|up
    · rcases le_or_gt (V w) (R/e) with ok|bad
      · have h1 : 1 ≤ flag B w + flag E w := by
          by_cases hx' : w ∈ E
          · rw [show flag E w = 1 from indicator_of_mem hx' _]
            exact le_add_of_nonneg_left hb
          have hb' := hh hs lo up ok hx'
          rw [show flag B w = 1 from indicator_of_mem hb' _]
          exact le_add_of_nonneg_right hx
        have h2 := le_mul_of_one_le_right hr.le h1
        linarith only [up,h2,hp,hv,hd]
      have h2 := (div_lt_iff₀' he).mp bad
      linarith only [up,h2,hd,hp,hn]
    have h2 : U w ≤ tailFactor q R * U w ^ q := cut_tail hq hr up
    linarith only [h2,hd,hv,hn]
  linarith only [hoff hs,hd,hp,hv,hn]

/-- Conditional Markov and power-tail estimates on the same sigma field.
    In particular no independence between the edit and profile is used. -/
theorem lower (hm : G ≤ m) (hq : 1 < q) (lim : Limits q c C D d R e)
    (budget : Budget P G S q c C D U V)
    (mb : MeasurableSet[m] B) (mx : MeasurableSet[m] E)
    (keep : ∀ᵐ w ∂P, w ∈ S → d ≤ U w → U w ≤ R → V w ≤ R/e → w ∉ E → w ∈ B)
    (miss : ∀ᵐ w ∂P, w ∈ S → P[flag E | G] w ≤ (d/R)/2) :
    ∀ᵐ w ∂P, w ∈ S → (d/R)/2 ≤ P[flag B | G] w := by
  letI : MeasurableSpace Ω := m
  let Z := fun w => U w ^ q
  let a := tailFactor q R
  have hr := lim.high
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.rpow_nonneg hr.le _)
  have ib : Integrable (flag B) P := (integrable_const _).indicator mb
  have ix : Integrable (flag E) P := (integrable_const _).indicator mx
  have id₀ : Integrable (fun _ : Ω => d) P := integrable_const _
  have iz : Integrable Z P := budget.power
  have it := iz.smul a
  have iv := budget.cost.smul e
  have iu := (ib.add ix).smul R
  have mono := condExp_mono (m:=G) budget.mass (((id₀.add it).add iv).add iu)
    (pointwise hq lim budget keep)
  filter_upwards [mono,condExp_add ((id₀.add it).add iv) iu G,condExp_add (id₀.add it) iv G,
    condExp_add id₀ it G,condExp_smul (μ:=P) a Z G,condExp_smul (μ:=P) e V G,
    condExp_smul (μ:=P) R (flag B + flag E) G,condExp_add ib ix G,
    budget.first,budget.upper,budget.loss,miss] with w h h₁ h₂ h₃ ht hv hr' hsum h₄ h₅ h₆ h₇ hs
  change P[U | G] w ≤ P[(fun _ : Ω => d) + a • Z + e • V + R • (flag B + flag E) | G] w at h
  rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, Pi.add_apply, condExp_const hm,
    ht, hv, hr', Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, hsum, Pi.add_apply] at h
  have hi : a * P[Z | G] w ≤ d := (mul_le_mul_of_nonneg_left (h₅ hs) ha).trans lim.power
  have hj := (mul_le_mul_of_nonneg_left (h₆ hs) lim.slope.le).trans lim.cost
  have heq : d / R / 2 = d / 2 / R := by ring
  have hx := (le_div_iff₀' hr).mp ((h₇ hs).trans_eq heq)
  rw [heq]
  apply (div_le_iff₀' hr).mpr
  linarith only [h,h₄ hs,lim.mean,hi,hj,hx]

#print axioms limits
#print axioms pointwise
#print axioms lower
end DS5.Gate09
