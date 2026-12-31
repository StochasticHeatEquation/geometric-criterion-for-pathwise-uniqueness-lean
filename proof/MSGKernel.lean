import MSGRecord

/- Read the lower-path window and the intermediate difference from the
   same future record. The first event is a function of the past. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open Local16 VisitPair
open Local17.Physical (powerIndex)
universe w
variable {α γ : ℝ}

variable (d : ManyLog.Data α γ) (W : ManyLog.Windows) (i : ℕ) (x : ℝ)

def retained (α γ : ℝ) (W : ManyLog.Windows) (i : ℕ) (x : ℝ) : Set Starts :=
  {a | (heat (W.H*W.u i) x a.2 ≤ W.C₀*(W.u i)^powerIndex α γ ∧
        W.c₀*W.massUnit α γ i ≤ mass (ball x (W.r i)) a.2) ∧
      total a.1 - total a.2 ≤ W.massUnit α γ i}

def accept : Set State :=
  {y | mass (ball x (W.R*W.r i)) y ≤ W.C₁*W.η d i ∧
    heat (2*W.u i) x y ≤ W.C₁*(W.u i)^powerIndex α γ}

def pay (p : Starts) :=
  (accept d W i x).indicator (fun y => diff (ball x (W.R*W.r i/4)) p.1 y) p.2

theorem measurable_accept : MeasurableSet (accept d W i x) :=
  (measurableSet_le (meas_mass measurableSet_Ioo) measurable_const).inter
    (measurableSet_le (meas_heat _ _) measurable_const)

theorem measurable_retained : MeasurableSet (retained α γ W i x) := by
  have m : Measurable total := meas_mass MeasurableSet.univ
  exact ((measurableSet_le ((meas_heat _ _).comp measurable_snd) measurable_const).inter
    (measurableSet_le measurable_const ((meas_mass measurableSet_Ioo).comp measurable_snd))).inter
    (measurableSet_le ((m.comp measurable_fst).sub (m.comp measurable_snd)) measurable_const)

theorem measurable_pay : Measurable (pay d W i x) := by
  have m := meas_mass (show MeasurableSet (ball x (W.R*W.r i/4)) from measurableSet_Ioo)
  have h := ((m.comp (measurable_fst (β:=State))).sub (m.comp measurable_snd)).indicator
    ((measurable_accept d W i x).preimage measurable_snd)
  convert h using 1
  funext a
  by_cases ha : a.2 ∈ accept d W i x <;> simp [pay,ha,diff]

variable {D : Type} [MeasurableSpace D]
def kernel (f : State × D → State) (q : Starts × D) :=
  (retained α γ W i x).indicator (fun a => pay d W i x
    (f (intermediate (ball x (W.r i)) a,q.2),f (a.2,q.2))) q.1

theorem measurable_kernel {f : State × D → State} (mf : Measurable f) :
    Measurable (kernel d W i x f) := by
  have mm := meas_mid (show MeasurableSet (ball x (W.r i)) from measurableSet_Ioo)
  have h : Measurable (fun q : Starts × D => pay d W i x
      (f (intermediate (ball x (W.r i)) q.1,q.2),f (q.1.2,q.2))) :=
    (measurable_pay d W i x).comp
      ((mf.comp ((mm.comp measurable_fst).prodMk measurable_snd)).prodMk
        (mf.comp (measurable_fst.snd.prodMk measurable_snd)))
  convert h.indicator ((measurable_retained (α:=α) (γ:=γ) W i x).preimage measurable_fst) using 1
  funext a
  by_cases ha : a.1 ∈ retained α γ W i x <;> simp [kernel,ha]

variable (p : ManyLog.Pair.{w} α γ) (l : ℕ) (t : ℝ)
theorem elapsed (hl : l < W.J d i) (ht : t ∈ Icc (5/4:ℝ) (3/2)) :
    (W.s₁ i t).toNNReal + (W.u i).toNNReal * (W.dur d i l).toNNReal =
      (W.time d i l t).toNNReal := by
  obtain ⟨h₀,h₁,h₂,_⟩ := W.ordered_times d i l hl ht
  have hs := h₀.trans h₁.le
  have hu := W.u_pos i
  have hd := zero_le_one.trans (W.dur_ok d i l hl).1
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hs,
    Real.coe_toNNReal _ hu.le, Real.coe_toNNReal _ hd, Real.coe_toNNReal _ (hs.trans h₂.le)]
  unfold ManyLog.Windows.time ManyLog.Windows.dur
  rw [mul_add,mul_one,mul_div_cancel₀ _ hu.ne',add_assoc]

include d in
theorem restrict_at :
    ∀ᵐ ω ∂p.P, restrictGap (ball x (W.r i)) (past p.X p.Y (W.s₁ i t).toNNReal ω) =
      W.cutStart p i t x ω := by
  filter_upwards [p.order_all d.admissible] with ω ho
  have eq := Local18.variation_of_sum (delta_eq (ho (W.s₁ i t).toNNReal))
  exact congrArg (fun μ : State => μ.restrict (ball x (W.r i))) eq

end Unified.ManySamples
