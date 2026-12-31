import DF5R3WhiteBlocks

/-! Scaling of energy stops, including infinity. The two unscaled fields
and the scaled field can be stopped at exactly corresponding times. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local20.Window.White
set_option maxHeartbeats 1800000

open Shift.Transport TopologicalSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {h : ℝ≥0} (hh : 0 < h) (x : ℝ)

abbrev Stop := WithTop ℝ≥0

def speedUp (h : ℝ≥0) := WithTop.map (fun a : ℝ≥0 => a / h)
def slowDown (h : ℝ≥0) := WithTop.map (fun a : ℝ≥0 => h * a)

include hh in
theorem faster (a b : Stop) : speedUp h a ≤ b ↔ a ≤ slowDown h b := by
  induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe
  · exact iff_of_true le_top le_top
  · rename_i b
    exact iff_of_false (not_le.mpr (WithTop.coe_lt_top b)) (not_le.mpr (WithTop.coe_lt_top (h*b)))
  · exact iff_of_true le_top le_top
  · rename_i a b
    change ((↑(a/h):Stop) ≤ ↑b) ↔ ((↑a:Stop) ≤ ↑(h*b))
    rw [WithTop.coe_le_coe,WithTop.coe_le_coe,div_le_iff₀ hh,mul_comm h]

include hh in
theorem slower (a b : Stop) : slowDown h a ≤ b ↔ a ≤ speedUp h b := by
  induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe
  · exact iff_of_true le_top le_top
  · rename_i b
    exact iff_of_false (not_le.mpr (WithTop.coe_lt_top b)) (not_le.mpr (WithTop.coe_lt_top (b/h)))
  · exact iff_of_true le_top le_top
  · rename_i a b
    change ((↑(h*a):Stop) ≤ ↑b) ↔ ((↑a:Stop) ≤ ↑(b/h))
    rw [WithTop.coe_le_coe,WithTop.coe_le_coe,le_div_iff₀ hh,mul_comm h]

theorem fast_stop {τ : Ω → Stop} (hτ : IsStoppingTime F τ) :
    IsStoppingTime (speed F hh) (fun ω => speedUp h (τ ω)) := by
  intro t
  simp only [faster hh]
  exact hτ (h*t)

theorem slow_stop {τ : Ω → Stop} (hτ : IsStoppingTime (speed F hh) τ) :
    IsStoppingTime F (fun ω => slowDown h (τ ω)) := by
  intro t
  simp only [slower hh]
  have hu : MeasurableSet[F (h*(t/h))] {ω | τ ω ≤ (↑(t/h):Stop)} := hτ (t/h)
  rw [mul_div_cancel₀ _ hh.ne'] at hu
  exact hu

include hh in
theorem scale_range (a b : ℝ≥0) : a/h ∈ Ioc (0:ℝ≥0) (b/h) ↔ a ∈ Ioc (0:ℝ≥0) b := by
  rw [mem_Ioc,mem_Ioc,div_le_div_iff_of_pos_right hh,lt_div_iff₀ hh,zero_mul]

variable {H K J : ℝ≥0 → Ω → ℝ → ℝ}
def relates (h : ℝ≥0) (x : ℝ) (H K J : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ (s : ℝ≥0) (ω : Ω) (y : ℝ),
    gain h * J (s/h) ω (backSpace h x y) = H s ω y - K s ω y

include hh in
theorem stopped_field (he : relates h x H K J) (τ : Ω → Stop) (T : ℝ≥0) (z : Cube Ω) :
    gain h * zeroExtendField (timeWindow 0 (T/h) (stopField τ J)) (reverseMap h x z) =
      zeroExtendField (timeWindow 0 T (stopField (slowDown h ∘ τ) H)) z -
      zeroExtendField (timeWindow 0 T (stopField (slowDown h ∘ τ) K)) z := by
  obtain ⟨t,ω,y⟩ := z
  have hp : 0 < (h:ℝ) := hh
  by_cases ht : 0 ≤ t
  · have hu : (t/(h:ℝ)).toNNReal = t.toNNReal/h := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (div_nonneg ht hp.le),NNReal.coe_div,Real.coe_toNNReal _ ht]
    have hv : ((↑(t.toNNReal/h) : Stop) ≤ τ ω) ↔
        (t.toNNReal : Stop) ≤ slowDown h (τ ω) := faster hh (t.toNNReal:Stop) (τ ω)
    have hp' : 0 < t.toNNReal/h ↔ 0 < t.toNNReal := by rw [lt_div_iff₀ hh,zero_mul]
    simp only [zeroExtendField,reverseMap,Prod.map_apply,ite_eq_left ht,
      ite_eq_left (div_nonneg ht hp.le),hu,timeWindow,scale_range hh,stopField,
      id_eq,hp',hv,Function.comp_apply]
    split_ifs <;> first | exact he _ _ _ | simp
  · have hu : ¬ 0 ≤ t/(h:ℝ) := fun a => ht (by simpa only [zero_mul] using (le_div_iff₀ hp).mp a)
    simp [zeroExtendField,reverseMap,ht,hu]

theorem stopped_transfer (W : WhiteNoise P F) (he : relates h x H K J)
    (p : PredictableField F H) (q : PredictableField F K)
    (r : PredictableField (speed F hh) J)
    {τ : Ω → Stop} (a : IsStoppingTime (speed F hh) τ)
    (b : MemLp (zeroExtendField (stopField (slowDown h ∘ τ) H)) 2 (μ P))
    (c : MemLp (zeroExtendField (stopField (slowDown h ∘ τ) K)) 2 (μ P))
    (d : MemLp (zeroExtendField (stopField τ J)) 2 (μ P)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, integralUpTo W (p.stopField (slow_stop hh a)) b T ω -
        integralUpTo W (q.stopField (slow_stop hh a)) c T ω =
      integralUpTo (normalized hh x W) (r.stopField a) d (T/h) ω := by
  have eq := transfer hh x W
    ((p.stopField (slow_stop hh a)).timeWindow 0 T)
    ((q.stopField (slow_stop hh a)).timeWindow 0 T) ((r.stopField a).timeWindow 0 (T/h))
    (timeWindow_memLp b 0 T) (timeWindow_memLp c 0 T) (timeWindow_memLp d 0 (T/h))
    (stopped_field hh x he τ T)
  unfold integralUpTo
  rw [eq]
  exact (Lp.coeFn_sub _ _).symm

variable [F.IsRightContinuous] [F.IsComplete P]

omit [F.IsComplete P] in
private theorem before_mem {τ : Ω → Stop} (p : PredictableField F H) {n : ℕ} (hτ : IsStoppingTime F τ)
    (hb : ∀ ω, τ ω ≤ energyStop H n ω) :
    MemLp (zeroExtendField (stopField τ H)) 2 (volume.prod (P.prod volume)) := by
  rw [← stopField_stopField (σ := τ) (τ := energyStop H n) hb]
  exact stopField_memLp hτ (p.memLp_energyStop n)


theorem local_at (W : WhiteNoise P F) (he : relates h x H K J)
    (p : PredictableField F H) (q : PredictableField F K) (r : PredictableField (speed F hh) J)
    (f : LocallySquareIntegrable P H) (g : LocallySquareIntegrable P K)
    (j : LocallySquareIntegrable P J) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, localIntegral W p f T ω - localIntegral W q g T ω =
      localIntegral (normalized hh x W) r j (T/h) ω := by
  let τ := fun n ω => min (energyStop J n ω)
    (min (speedUp h (energyStop H n ω)) (speedUp h (energyStop K n ω)))
  have a (n : ℕ) : IsStoppingTime (speed F hh) (τ n) :=
    (r.isStoppingTime_energyStop n).min ((fast_stop hh (p.isStoppingTime_energyStop n)).min
      (fast_stop hh (q.isStoppingTime_energyStop n)))
  have b (n : ℕ) := before_mem (P:=P) (n:=n) p (slow_stop hh (a n))
    (fun ω => (slower hh _ _).mpr ((min_le_right ..).trans (min_le_left ..)))
  have c (n : ℕ) := before_mem (P:=P) (n:=n) q (slow_stop hh (a n))
    (fun ω => (slower hh _ _).mpr ((min_le_right ..).trans (min_le_right ..)))
  have d (n : ℕ) := before_mem (P:=P) (n:=n) r (a n) (fun _ => min_le_left ..)
  let V := normalized hh x W
  filter_upwards [(f.isLocalizingSequence p).tendsto_top,
    (g.isLocalizingSequence q).tendsto_top,(j.isLocalizingSequence r).tendsto_top,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W p f (slow_stop hh (a n)) (b n) T,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W q g (slow_stop hh (a n)) (c n) T,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop V r j (a n) (d n) (T/h),
    ae_all_iff.mpr fun n => stopped_transfer hh x W he p q r (a n) (b n) (c n) (d n) T]
      with ω hp hq hr hf hg hj hs
  have ht := lt_mem_nhds (WithTop.coe_lt_top T)
  obtain ⟨n,hn,hk,hl⟩ := ((hp.eventually ht).and
    ((hq.eventually ht).and (hr.eventually (lt_mem_nhds (WithTop.coe_lt_top (T/h)))))).exists
  have aux (a : Stop) (ha : (T:Stop) ≤ a) : (↑(T/h):Stop) ≤ speedUp h a := by
    apply (slower hh _ _).mp
    change (↑(h*(T/h)):Stop) ≤ a
    rwa [mul_div_cancel₀ _ hh.ne']
  have hu : (↑(T/h):Stop) ≤ τ n ω := le_min hl.le (le_min (aux _ hn.le) (aux _ hk.le))
  have hv : (T:Stop) ≤ slowDown h (τ n ω) := (faster hh _ _).mp hu
  rw [hf n hv,hg n hv,hj n hu,hs n]

theorem local_all (W : WhiteNoise P F) (he : relates h x H K J)
    (p : PredictableField F H) (q : PredictableField F K) (r : PredictableField (speed F hh) J)
    (f : LocallySquareIntegrable P H) (g : LocallySquareIntegrable P K)
    (j : LocallySquareIntegrable P J) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, localIntegral W p f T ω - localIntegral W q g T ω =
      localIntegral (normalized hh x W) r j (T/h) ω := by
  filter_upwards [ae_all_iff.mpr fun i => local_at hh x W he p q r f g j (denseSeq ℝ≥0 i)]
    with ω hw
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer
    (((localIntegral_spec W p f).1.1 ω).sub ((localIntegral_spec W q g).1.1 ω))
    (((localIntegral_spec (normalized hh x W) r j).1.1 ω).comp
      (show Continuous (fun t : ℝ≥0 => t/h) by fun_prop)) (funext hw))

end Unified.Local20.Window.White

#check @Unified.Local20.Window.White.faster
#print axioms Unified.Local20.Window.White.faster
#check @Unified.Local20.Window.White.slower
#print axioms Unified.Local20.Window.White.slower
#check @Unified.Local20.Window.White.fast_stop
#print axioms Unified.Local20.Window.White.fast_stop
#check @Unified.Local20.Window.White.slow_stop
#print axioms Unified.Local20.Window.White.slow_stop
#check @Unified.Local20.Window.White.stopped_field
#print axioms Unified.Local20.Window.White.stopped_field
#check @Unified.Local20.Window.White.stopped_transfer
#print axioms Unified.Local20.Window.White.stopped_transfer
#check @Unified.Local20.Window.White.local_at
#print axioms Unified.Local20.Window.White.local_at
#check @Unified.Local20.Window.White.local_all
#print axioms Unified.Local20.Window.White.local_all
