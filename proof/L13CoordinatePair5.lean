import L13Split14

/-! Gaussian linear order, item 5. Pair the genuine heat coefficient
with an L² test before summing the smooth coordinates. The representative
is used only inside the given nested almost-everywhere quantifiers. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.StabilityB
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16 Unified.LinearInputs16.Unique
open Unified.Physical27 SHEUnified.R2
open OrderChain.Analytic (domProof op)
open OrderChain.Rank (H)
open OrderChain.Smooth (Frame frame)
open OrderChain.SpatialInput (project)
open AnyRank.Caps.Channel (spatialProfile)
set_option maxHeartbeats 1200000

namespace Bridge
variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- The spatial representative lives on the smaller domain. No condition
on the larger multiplier is used outside that domain except boundedness
and measurability for the L² multiplication operator. -/
lemma coordinateCoeff (a : Frame) (i : Fin a.width)
    {F : Filtration ℝ≥0 m} {δ : Domain} (hδ : ValidDomain δ)
    {U : Set ℝ} {L L₀ : ℝ} {b c v : ScalarField Ω}
    (hb : Multiplier F (spatialDomain δ) b L) (hc : Multiplier F U c L₀)
    (he : ∀ s ω z, z ∈ spatialDomain δ → b s ω z = c s ω z)
    {s t : ℝ≥0} (hs : s < t) (ω : Ω) (x : H)
    (hx : ⇑x =ᵐ[volume] onD (spatialDomain δ) v s ω)
    (f : ℝ → ℝ) (hf : MemLp f 2 volume) :
    ⟪hf.toLp _,op hδ s t
      (OrderChain.Rank.act (fun z => Real.sqrt 2 * c s ω z * a.e i z) x)⟫ =
      Real.sqrt 2 * OrderChain.Rows.coeff a
        (testField (spatialDomain δ) (analyticRows δ hδ) f t b v s ω) i := by
  obtain ⟨C,_,hC⟩ := a.uniform
  let g := fun z => Real.sqrt 2 * c s ω z * a.e i z
  have mg : Measurable g :=
    (measurable_const.mul (AnyRank.Delayed.coeff hc.pred s ω)).mul (a.meas i)
  have bg (z : ℝ) : |g z| ≤ Real.sqrt 2 * L₀ * C := by
    have bound : |c s ω z| ≤ L₀ := by
      simpa only [Real.norm_eq_abs] using hc.bound s ω z
    unfold g
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg _))
      (hC i z) (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hc.nonneg)
  change ⟪hf.toLp _,op hδ s t (OrderChain.Rank.act g x)⟫ = _
  rw [op_pair hδ hs f hf,OrderChain.Rows.coeff,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [OrderChain.Rank.act_ae mg bg x,hx] with z hz hv
  have hz' : OrderChain.Rank.act g x z = g z * x z := hz
  rw [hz',hv]
  simp only [g,onD,testField,smul_eq_mul]
  by_cases hd : z ∈ spatialDomain δ
  · rw [indicator_of_mem hd,analytic_propTest δ hδ f t s hd,he s ω z hd]
    ring
  rw [indicator_of_notMem hd,hb.supp s ω z hd]
  simp

omit m in
/-- Convert the actual zero-extended time window to real time,
including negative times and the left endpoint. -/
lemma coordinateWindow (G : ScalarField Ω) (s t : ℝ≥0) (r : ℝ) (ω : Ω) (y : ℝ) :
    zeroExtendField (timeWindow s t G) (r,ω,y) =
      if r ∈ Ioc (s:ℝ) (t:ℝ) then G r.toNNReal ω y else 0 := by
  have hs : 0 ≤ (s:ℝ) := s.val_nonneg
  simp only [zeroExtendField,timeWindow,mem_Ioc,
    Real.lt_toNNReal_iff_coe_lt,Real.toNNReal_le_iff_le_coe]
  split_ifs <;> first | rfl | grind

/-- The order of the null sets is time, sample, and space. In fact the
last equality holds at every spatial point of the smooth projection. -/
theorem coordinatePair (a : Frame) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] :
    CoordinatePair a P F := by
  intro T δ hδ U L L₀ b c v X hb hc he _ hx t ht f M _ _ hf
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hx,
    (ae_restrict_iff' measurableSet_Ioc).mp (time_lt t)] with r hr hlt
  by_cases hi : r ∈ Ioc ((0:ℝ≥0):ℝ) (t:ℝ)
  · filter_upwards [hr ⟨hi.1,hi.2.trans (NNReal.coe_le_coe.mpr ht)⟩] with ω hw
    have key (i : Fin a.width) :
        ⟪hf.toLp _,AnyRank.Innovations.integrand (spatialProfile a) (domProof δ hδ)
          c X 0 t i r ω⟫ = Real.sqrt 2 * OrderChain.Rows.coeff a
            (testField (spatialDomain δ) (analyticRows δ hδ) f t b v r.toNNReal ω) i := by
      simp only [AnyRank.Innovations.integrand,ite_eq_left hi]
      exact coordinateCoeff a i hδ (v:=v) hb hc he (hlt hi) ω (X r.toNNReal ω) hw f hf
    refine ae_of_all _ fun y => ?_
    rw [coordinateWindow,ite_eq_left hi]
    simp only [project,OrderChain.Rows.row,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [key i]
    ring
  · refine ae_of_all _ fun ω => ae_of_all _ fun y => ?_
    rw [coordinateWindow,ite_eq_right hi]
    simp only [AnyRank.Innovations.integrand,ite_eq_right hi,inner_zero_right,
      zero_mul,Finset.sum_const_zero,mul_zero]

/-- The exact family of instances consumed by Bridge.white_borel. -/
example (P : Measure Ω) (F : Filtration ℝ≥0 m)
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] :
    ∀ k, CoordinatePair (frame k) P F :=
  fun k => coordinatePair (frame k) P F

end Bridge
end OrderChain.StabilityB

set_option pp.universes true
#check @OrderChain.StabilityB.Bridge.coordinateCoeff
#print axioms OrderChain.StabilityB.Bridge.coordinateCoeff
#check @OrderChain.StabilityB.Bridge.coordinateWindow
#print axioms OrderChain.StabilityB.Bridge.coordinateWindow
#check @OrderChain.StabilityB.Bridge.coordinatePair
#print axioms OrderChain.StabilityB.Bridge.coordinatePair
