import Unified.DotTakeover.G04Laplace.G04WeightedPrefixR3
import Unified.DotTakeover.G04Laplace.G04GeneralRateR4
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.ArcTest

def boundedHeatTest (R : ℝ) (f : ℝ →ᵇ ℝ) (s : ℝ≥0) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨Mild.heat f (R-s), by
      exact (Mild.heat_cont f).comp (show Continuous (fun x : ℝ => (R-(s:ℝ),x)) by fun_prop)⟩
    (2*‖f‖) (by
      intro x y
      change dist (Mild.heat f (R-s) x) (Mild.heat f (R-s) y) ≤ 2*‖f‖
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [Mild.heat_bound f (R-s) x,Mild.heat_bound f (R-s) y]))

theorem weightedPair_fixed_cont (R : ℝ) (f : ℝ →ᵇ ℝ) (s : ℝ≥0) :
    Continuous (fun ν : Iterate.Space => weightedPair R f ν s) :=
  FiniteMeasure.continuous_integral (boundedHeatTest R f s)

theorem weightedPair_joint (R : ℝ) (f : ℝ →ᵇ ℝ) :
    Measurable (fun p : ℝ≥0 × Iterate.Space => weightedPair R f p.2 p.1) := by
  apply measurable_uncurry_of_continuous_of_measurable (u:=fun s ν => weightedPair R f ν s)
  · intro ν
    exact (Mild.pair_heat_cont ν f).comp (continuous_const.sub NNReal.continuous_coe)
  · intro s
    exact SHEClosed.Conditional.pairing_measurable (boundedHeatTest R f s)

theorem weightedPre_meas (X : ℝ≥0 → Iterate.Space) (hc : IsCadlag X) (R : ℝ) (f : ℝ →ᵇ ℝ) :
    Measurable (weightedPre X R f) := by
  have hXpast (n : ℕ) : Measurable (fun s : ℝ≥0 => X (Weights.past n s)) :=
    (measurable_of_countable (fun k : ℕ => X (((k-1:ℕ):ℝ≥0)/(n+1)))).comp
      (measurable_coe_nnreal_real.mul_const ((n:ℝ)+1)).nat_ceil
  let Z (n : ℕ) (s : ℝ) := weightedPair R f (X (Weights.past n s.toNNReal)) s.toNNReal
  have hm (n : ℕ) : Measurable (Z n) := by
    have hmap : Measurable (fun s : ℝ => (s.toNNReal,X (Weights.past n s.toNNReal))) :=
      measurable_real_toNNReal.prodMk ((hXpast n).comp measurable_real_toNNReal)
    change Measurable (fun s : ℝ => (fun p : ℝ≥0 × Iterate.Space => weightedPair R f p.2 p.1)
      (s.toNNReal,X (Weights.past n s.toNNReal)))
    exact @Measurable.comp _ _ _ _ _ _ (fun p : ℝ≥0 × Iterate.Space => weightedPair R f p.2 p.1)
      (fun s : ℝ => (s.toNNReal,X (Weights.past n s.toNNReal))) (weightedPair_joint R f) hmap
  have he : weightedPre X R f = fun s => liminf (fun n => Z n s) atTop := by
    funext s
    unfold weightedPre Z
    by_cases hs : 0 < s.toNNReal
    · exact (((weightedPair_fixed_cont R f s.toNNReal).tendsto _).comp
        ((hc.tendsto_nhdsLT_leftLim _).comp (Weights.approach hs))).liminf_eq.symm
    · have h0 : s.toNNReal = 0 := le_antisymm (le_of_not_gt hs) bot_le
      have hbot : 𝓝[<] (0:ℝ≥0) = ⊥ := by simp [nhdsWithin]
      simp only [h0,leftLim_eq_of_eq_bot _ hbot]
      have ez (n : ℕ) : Weights.past n 0 = 0 := by simp [Weights.past]
      simp [ez]
  rw [he]
  exact Measurable.liminf hm

theorem weightedPre_bounded (X : ℝ≥0 → Iterate.Space) (R : ℝ) (f : ℝ →ᵇ ℝ)
    (hfn : ∀ x, 0 ≤ f x) (s : ℝ) :
    Real.exp (-weightedPre X R f s) ≤ 1 :=
  (Real.exp_le_one_iff).mpr (neg_nonpos.mpr (weightedPair_nonneg R f hfn _ _))

end G04.Dual.ArcTest

namespace G04.Dual.Weights
open ArcTest SourceR2
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {V : Paths.Process Ω}

def weightedLeft (V : Paths.Process Ω) (R : ℝ) (f : ℝ →ᵇ ℝ) (p : ℝ≥0 × Ω) :=
  liminf (fun n => weightedPair R f (V (past n p.1) p.2) p.1) atTop

theorem weightedLeft_pred (ha : Adapted F V) (R : ℝ) (f : ℝ →ᵇ ℝ) :
    Measurable[F.predictable] (weightedLeft V R f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := SheTheorem.Picard.predictable_time
  let Z (n : ℕ) (p : ℝ≥0 × Ω) := weightedPair R f (V (past n p.1) p.2) p.1
  have h (n : ℕ) : Measurable (Z n) := by
    have hmap : Measurable (fun p : ℝ≥0 × Ω => (p.1,V (past n p.1) p.2)) :=
      ht.prodMk (past_pred ha n)
    change Measurable (fun p : ℝ≥0 × Ω => (fun z : ℝ≥0 × Iterate.Space => weightedPair R f z.2 z.1)
      (p.1,V (past n p.1) p.2))
    exact @Measurable.comp _ _ _ _ _ _ (fun z : ℝ≥0 × Iterate.Space => weightedPair R f z.2 z.1)
      (fun p : ℝ≥0 × Ω => (p.1,V (past n p.1) p.2)) (weightedPair_joint R f) hmap
  exact Measurable.liminf h

theorem weightedLeft_eq {ω : Ω} (hc : IsCadlag (fun s => V s ω)) (R : ℝ) (f : ℝ →ᵇ ℝ) (s : ℝ) :
    weightedLeft V R f (s.toNNReal,ω) = weightedPre (fun t => V t ω) R f s := by
  unfold weightedLeft weightedPre
  by_cases hs : 0 < s.toNNReal
  · exact (((weightedPair_fixed_cont R f s.toNNReal).tendsto _).comp
      ((hc.tendsto_nhdsLT_leftLim _).comp (approach hs))).liminf_eq
  · have h0 : s.toNNReal = 0 := le_antisymm (le_of_not_gt hs) bot_le
    have hbot : 𝓝[<] (0:ℝ≥0) = ⊥ := by simp [nhdsWithin]
    simp only [h0,leftLim_eq_of_eq_bot _ hbot]
    have ez (n : ℕ) : past n 0 = 0 := by simp [past]
    simp [ez]

/-- Nonnegative predictable representative of the exact Laplace jump loss.
The max at zero only affects exceptional paths; the actual pair is
nonnegative for nonnegative f and finite positive measures. -/
def jumpLaplaceWeight (V : Paths.Process Ω) (R : ℝ) (f : ℝ →ᵇ ℝ) (q : Domain Ω) :=
  ENNReal.ofReal (Real.exp (-(max (weightedLeft V R f q.1) 0))) *
    ENNReal.ofReal (loss (q.2.2 * Mild.heat f (R-q.1.1) q.2.1))

theorem jumpLaplaceWeight_pred (ha : Adapted F V) (R : ℝ) (f : ℝ →ᵇ ℝ) :
    Measurable[F.predictable.prod inferInstance] (jumpLaplaceWeight V R f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := SheTheorem.Picard.predictable_time
  have h1 : Measurable (fun q : Domain Ω => max (weightedLeft V R f q.1) (0:ℝ)) :=
    ((weightedLeft_pred ha R f).comp measurable_fst).max measurable_const
  have h2 : Measurable (fun q : Domain Ω => Mild.heat f (R-q.1.1) q.2.1) :=
    (Mild.heat_cont f).measurable.comp
      ((measurable_const.sub (measurable_coe_nnreal_real.comp (ht.comp measurable_fst))).prodMk measurable_snd.fst)
  have hl : Measurable loss := by unfold loss; fun_prop
  unfold jumpLaplaceWeight
  exact h1.neg.exp.ennreal_ofReal.mul ((measurable_snd.snd.mul h2 |> hl.comp).ennreal_ofReal)

theorem jumpLaplaceWeight_eq (hc : IsCadlag (fun s => V s ω)) (R : ℝ) (f : ℝ →ᵇ ℝ)
    (hfn : ∀ x, 0 ≤ f x) (i : Hit) (ht : 0 ≤ i.s) :
    jumpLaplaceWeight V R f ((i.s.toNNReal,ω),i.y,i.z) =
      ENNReal.ofReal (Real.exp (-weightedPre (fun t => V t ω) R f i.s)) *
        ENNReal.ofReal (loss (weightedHit R f i).z) := by
  unfold jumpLaplaceWeight
  have hn : 0 ≤ weightedPre (fun t => V t ω) R f i.s := weightedPair_nonneg R f hfn _ _
  rw [weightedLeft_eq hc R f i.s,max_eq_left hn]
  simp [weightedHit,Real.coe_toNNReal _ ht]

end G04.Dual.Weights
#print axioms G04.Dual.ArcTest.weightedPair_fixed_cont
#print axioms G04.Dual.ArcTest.weightedPair_joint
#print axioms G04.Dual.ArcTest.weightedPre_meas
#print axioms G04.Dual.Weights.weightedLeft_pred
#print axioms G04.Dual.Weights.weightedLeft_eq
#print axioms G04.Dual.Weights.jumpLaplaceWeight_pred
#print axioms G04.Dual.Weights.jumpLaplaceWeight_eq
