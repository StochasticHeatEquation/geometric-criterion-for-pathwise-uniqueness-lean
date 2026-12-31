import Unified.DotTakeover.SampleUpperRead
import Unified.Local16.HitOscillationGlue14
import DotBias6.Low
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation
open SHEG14.FirstHit (PaperGrid sampleGrid sampleTerminal meshSize samplingTau samplingTau_eq
  samplingDelta samplingEta samplingCount_mul_le samplingUnit samplingUnit_pos meshSize_le_one
  samplingS1 sampleE sampleG sampleW sampleH innerBall outerBall fullBall testOne first hit hitWeight
  hitWeight_first hitWeight_miss hitWeight_le_one oscLog)
open Unified.Local16.Window05 (k massPower)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

theorem normalized_testOne_eq {Ω : Type*} (X Y : Paths.Process Ω) (t : ℝ≥0)
    {B : Set ℝ} (hB : MeasurableSet B) (w : Ω) :
    normalized X Y t (testOne B) w = piMass X Y t B w := by
  unfold normalized testOne piMass
  simp [lintegral_indicator hB,Measure.restrict_apply MeasurableSet.univ]

theorem first_fin_eq {Ω : Type*} (J : ℕ) (H : ℕ → Set Ω) (i : Fin J) :
    first (fun j : Fin J => H j.val) i = firstSlice H i.val := by
  ext w
  constructor
  · intro hw
    refine ⟨hw.1,?_⟩
    intro j hj he
    let j' : Fin J := ⟨j,hj.trans i.isLt⟩
    exact hw.2 (mem_iUnion.mpr ⟨⟨j',hj⟩,he⟩)
  · intro hw
    refine ⟨hw.1,?_⟩
    intro he
    obtain ⟨j,hj⟩ := mem_iUnion.mp he
    exact hw.2 j.val.val j.property hj

theorem weight_fin_real_eq {Ω : Type*} [MeasurableSpace Ω] (J : ℕ) (H : ℕ → Set Ω) (V : ℕ → Ω → ℝ≥0∞) (w : Ω) :
    firstWeightReal J H (fun j w => (V j w).toReal) w =
      (hitWeight (fun j : Fin J => H j.val) (fun j : Fin J => V j.val) w).toReal := by
  classical
  by_cases hh : w∈hit (fun j : Fin J => H j.val)
  · rw [← SHEG14.FirstHit.first_union] at hh
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    rw [hitWeight_first _ hi]
    exact firstWeightReal_hit i.isLt (first_fin_eq J H i ▸ hi)
  · rw [hitWeight_miss _ hh,ENNReal.toReal_zero]
    apply firstWeightReal_miss
    intro j hj h
    exact hh (mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)

theorem oscLog_eq {Ω : Type*} (D : ℝ≥0 → Ω → ℝ) (r T : ℝ≥0) :
    oscLog D r T = DotBias6.osc D r T (Real.log 2) := by
  ext w
  constructor
  · rintro ⟨s,hs,t,ht,h⟩
    exact ⟨t,ht,s,hs,h.trans_le (le_abs_self _)⟩
  · rintro ⟨s,hs,t,ht,h⟩
    rcases lt_or_ge (Real.log (D s w)-Real.log (D t w)) 0 with hn|hn
    · rw [abs_of_neg hn,neg_sub] at h
      exact ⟨s,hs,t,ht,h⟩
    · rw [abs_of_nonneg hn] at h
      exact ⟨t,ht,s,hs,h⟩

theorem paper_time_eq (g : PaperGrid) (ht : 5/4≤g.t) :
    s1 (meshSize g.i) g.q (g.t:ℝ) = g.s1 ∧
    v0 (meshSize g.i) g.q (g.t:ℝ) = g.s1+g.q ∧
    vStar (meshSize g.i) g.q (g.t:ℝ) = g.T := by
  have hh : meshSize g.i ≤ g.t := (meshSize_le_one _).trans ((show (1:ℝ≥0)≤5/4 by exact_mod_cast (show (1:ℝ)≤5/4 by norm_num)).trans ht)
  have hh' : (meshSize g.i:ℝ) ≤ (g.t:ℝ) := NNReal.coe_le_coe.mpr hh
  have hs : s1 (meshSize g.i) g.q (g.t:ℝ) = g.s1 := by
    apply NNReal.eq
    unfold s1 PaperGrid.s1 samplingS1
    rw [Real.coe_toNNReal _ (by linarith [show 0≤(g.q:ℝ) from g.q.coe_nonneg]),NNReal.coe_add,NNReal.coe_sub hh]
    rfl
  have hv : v0 (meshSize g.i) g.q (g.t:ℝ) = g.s1+g.q := by
    apply NNReal.eq
    unfold v0 PaperGrid.s1 samplingS1
    rw [Real.coe_toNNReal _ (by linarith [show 0≤(g.q:ℝ) from g.q.coe_nonneg]),NNReal.coe_add,NNReal.coe_add,NNReal.coe_sub hh]
    unfold PaperGrid.q
    ring
  have hτ : (g.τ:ℝ)=tau (g.q:ℝ) := samplingTau_eq g.q
  refine ⟨hs,hv,?_⟩
  unfold vStar PaperGrid.T sampleTerminal
  rw [hv]
  have he : (2*tau (g.q:ℝ)).toNNReal = 2*g.τ := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by rw [← hτ]; positivity),NNReal.coe_mul,hτ]
    rfl
  rw [he]

theorem paper_weight_bridge {Ω : Type*} [MeasurableSpace Ω] (g : PaperGrid) (ht : 5/4≤g.t) (hD0 : 4≤g.D0)
    (α γ : ℝ) (X Y : Paths.Process Ω) (x R H0 c0 C0 C1 A : ℝ) (hA : 0≤A) (w : Ω) :
    let u := (g.q:ℝ)
    let h := (meshSize g.i:ℝ)
    let a := massPower α γ
    let V := fun j w => (piMass X Y (sampleTime (v0 h u g.t) (g.Δ a) j) (Metric.ball x (R*Real.sqrt u/2)) w).toReal
    let Cut := A*u^g.bStar*(tau u)^(-a)
    let I := fun j => earlySet Y h u (k α γ) H0 c0 C0 g.t x ∩ goodSet Y h u (k α γ) g.bStar C1 R (g.Δ a) g.t x j
    firstWeightReal (g.J a) (fun j => I j∩largeClass V Cut j) V w =
      (hitWeight (g.H α γ X Y x R H0 c0 C0 C1 A) (sampleW X Y (g.v a) x R g.q) w).toReal := by
  intro u h a V Cut I
  have htimes := paper_time_eq g ht
  let VN := fun j ω => piMass X Y (sampleTime (v0 h u g.t) (g.Δ a) j) (Metric.ball x (R*Real.sqrt u/2)) ω
  have hV : V = fun j ω => (VN j ω).toReal := rfl
  have hw (i : Fin (g.J a)) : sampleW X Y (g.v a) x R g.q i = VN i.val := by
    funext ω
    unfold sampleW innerBall
    rw [normalized_testOne_eq X Y _ measurableSet_ball]
    unfold VN
    have htime : g.v a i = sampleTime (v0 h u g.t) (g.Δ a) i.val := by
      rw [htimes.2.1]
      rfl
    rw [htime]
  have hh (i : Fin (g.J a)) : g.H α γ X Y x R H0 c0 C0 C1 A i = I i.val∩largeClass V Cut i.val := by
    have hEeq : sampleE Y g.s1 x g.q (k α γ) a H0 c0 C0 = earlySet Y h u (k α γ) H0 c0 C0 g.t x := by
      unfold sampleE earlySet
      rw [htimes.1]
      rfl
    have ht' : sampleTime (v0 h u g.t) (g.Δ a) i.val = g.v a i := by rw [htimes.2.1]; rfl
    have hGeq : sampleG Y (g.v a i) x g.q R g.η (k α γ) C1 = goodSet Y h u (k α γ) g.bStar C1 R (g.Δ a) g.t x i.val := by
      unfold sampleG goodSet
      rw [ht']
      rfl
    have hτ : (g.τ:ℝ)=tau (g.q:ℝ) := samplingTau_eq g.q
    have hC : 0≤Cut := by dsimp [Cut,u]; exact mul_nonneg (mul_nonneg hA (Real.rpow_nonneg g.q.coe_nonneg _)) (Real.rpow_nonneg (tau_pos (NNReal.coe_pos.mpr (samplingUnit_pos g.i hD0))).le _)
    unfold PaperGrid.H sampleH
    rw [hEeq,hGeq]
    change I i.val ∩ {ω | ENNReal.ofReal (A*g.η*(g.τ:ℝ)^(-a)) < sampleW X Y (g.v a) x R g.q i ω} = I i.val∩largeClass V Cut i.val
    congr 1
    ext ω
    have hfin : VN i.val ω ≠ ⊤ := ((piMass_le_one X Y _ _ _).trans_lt ENNReal.one_lt_top).ne
    have he : (ENNReal.ofReal Cut < VN i.val ω) ↔ Cut < (VN i.val ω).toReal := by
      rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin,ENNReal.toReal_ofReal hC]
    change ENNReal.ofReal (A*g.η*(g.τ:ℝ)^(-a)) < sampleW X Y (g.v a) x R g.q i ω ↔ Cut < (VN i.val ω).toReal
    rw [hw i,hτ,show A*g.η*(tau (g.q:ℝ))^(-a)=Cut from rfl]
    exact he
  rw [hV,weight_fin_real_eq]
  congr 2
  · funext i
    exact (hh i).symm
  · funext i
    exact (hw i).symm

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.paper_weight_bridge
#print axioms Unified.DotTakeover.SampleUpper.oscLog_eq

