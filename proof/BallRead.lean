import RayRows

/-! Scalarization of a stopped average. The time in the stopping event
is the time of the reported point, even though the Hilbert integral
is evaluated at time 1. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
namespace Unified.Local20.DC30
open scoped Unified.Conv
open Past (Plane)
open Unified.Theory12 (planeNoise frame clip causal LocalRead clip_read reads_scale
  Reads reads_congr row lineStart free_rows frame_stop_L2 window_pred reads_closed_event)
open Unified.Theory12.DC30 (lr lr_sections act_mem)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
    {κ : Type*} [Countable κ] {d : HilbertBasis κ ℝ Conv.Space}
    {b X : Ω → Field} {B : ℝ} {N : ℝ≥0 → Ω → Conv.Space}
    {τ : Ω → WithTop ℝ≥0} {μ : FiniteMeasure ℝ}

private theorem probe_time {H : ℝ≥0 → Ω → ℝ → ℝ} (W : WhiteNoise P F) {t : ℝ≥0} (p : PredictableField F H) (f : LocallySquareIntegrable P H)
    (hz : ∀ s ω y, t < s → H s ω y = 0) (T : ℝ≥0) :
    localIntegral W p f T =ᵐ[P] localIntegral W p f (min t T) := by
  have h (n : ℕ) := p.isStoppingTime_energyStop n
  have g (n : ℕ) := p.memLp_energyStop (P := P) n
  filter_upwards [(f.isLocalizingSequence p).tendsto_top,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W p f (h n) (g n) T,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W p f (h n) (g n) (min t T)]
    with ω hw ht hu
  obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  have he : integralUpTo W (p.stopField (h n)) (g n) T =
      integralUpTo W (p.stopField (h n)) (g n) (min t T) := by
    unfold integralUpTo
    congr 1
    funext s ω y
    by_cases hs : s ≤ t
    · simp [timeWindow,le_min_iff,hs]
    · simp only [timeWindow,stopField,hz s ω y (lt_of_not_ge hs)]
      split_ifs <;> rfl
  rw [ht n hn.le,hu n ((WithTop.coe_le_coe.mpr (min_le_right t T)).trans hn.le),he]


omit m in
theorem probe_causal (n : ℕ) (p : Plane) (b X : Ω → Field) :
    causal p.1.toNNReal (zeroExtendField (probeTest n p b X)) := by
  intro z hz
  by_cases h : p.1.toNNReal < z.1.toNNReal
  · simp [zeroExtendField,probe_after n p b X _ _ _ h,ite_self]
  · have hu : ¬0 < z.1.toNNReal := fun hu => hz ⟨hu,le_of_not_gt h⟩
    simp [zeroExtendField,probeTest,Tail.Scalar.test,timeWindow,hu,ite_self]

theorem probe_read (hb : Coefficient P B b) (pb : Tail.Pred F (readField b))
    (px : Tail.Pred F (readField X))
    {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (rawDriver (linearInput b X)) ω ≠ ∞}
    (j : Tail.Walsh W d (raw_pred (linear_pred pb px)) hf N)
    (ht : IsStoppingTime F τ) (n : ℕ) {p : Plane} (hp : p.1 ∈ Ioo (0:ℝ) 1)
    (hi : MemLp (fun z => mean n p (fun q => lr 1 (act B b) (stopField τ (unitInput X)) q z))
      2 (planeNoise P)) :
    ∃ Y, Reads W Y (fun z => mean n p (fun q => lr 1 (act B b) (stopField τ (unitInput X)) q z)) ∧
      ∀ᵐ ω ∂P, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω → ⟪probe n p,N 1 ω⟫_ℝ = Y ω := by
  have hq := Tail.Scalar.test_pred (raw_pred (linear_pred pb px)) 0 1 (probe n p)
  have hl := Tail.Scalar.test_local hf (probe n p)
  let t := p.1.toNNReal
  have hs : t ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using hp.2.le)
  have he := probe_time W hq hl (probe_after n p b X) 1
  rw [min_eq_left hs] at he
  have h : LocalRead W t (localIntegral W hq hl 1) (zeroExtendField (probeTest n p b X)) :=
    ⟨_,hq,hl,EventuallyEq.rfl,he⟩
  have hc := probe_clip hb pb X τ n hp
  have hm : MemLp (clip τ (zeroExtendField (probeTest n p b X))) 2 (planeNoise P) := by
    refine (hi.const_mul (Real.sqrt 2)⁻¹).ae_eq ?_
    filter_upwards [hc] with z hz
    rw [hz,inv_mul_cancel_left₀ (by positivity)]
  obtain ⟨Y,hY,hy⟩ := clip_read h (probe_causal n p b X) ht hm
  refine ⟨_,reads_congr (reads_scale (Real.sqrt 2) hY) EventuallyEq.rfl hc,?_⟩
  filter_upwards [Tail.Scalar.at_time j (probe n p) 1,hy] with ω hw hx
  intro ha
  exact hw.trans (congrArg (Real.sqrt 2 * ·) (hx ha))

set_option maxHeartbeats 350000 in
theorem clipped_raw (hB : 0 ≤ B) (hb : Coefficient P B b) (pb : Tail.Pred F (readField b))
    (px : Tail.Pred F (readField X))
    {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (rawDriver (linearInput b X)) ω ≠ ∞}
    (j : Tail.Walsh W d (raw_pred (linear_pred pb px)) hf N)
    (hx : RawMild P (fun _ => Conv.init 1 μ) N X) (k : ℕ) :
    ∀ᵐ p ∂volume, p ∈ Theory12.slab 1 →
      ∃ Y, Reads W Y (lr 1 (act B b) (stopField (energyStop (unitInput X) k) (unitInput X)) p) ∧
        ∀ᵐ ω ∂P, (p.1.toNNReal : WithTop ℝ≥0) ≤ energyStop (unitInput X) k ω →
          row (frame 1 (unitInput X)) p ω - lineStart μ p = Y ω := by
  let V := stopField (energyStop (unitInput X) k) (unitInput X)
  have ht := (unit_pred px).isStoppingTime_energyStop k
  have pv : PredictableField F V := (unit_pred px).stopField ht
  have mc := act_meas B pb
  have hi := act_mem mc (act_le hB b) pv (frame_stop_L2 (P := P) 1 (unit_pred px) k)
  obtain ⟨hm',hl⟩ := ray_rows mc pv hi
  have hy := raw_output (μ := μ) (N := N) px ((j.1 1).mono (F.le _) le_rfl) hx
  have hg := lr_sections (T := 1) zero_lt_one mc pv hi
  filter_upwards [hl,hg,hy] with p hp hi' he
  intro hs
  refine reads_closed_event (W := W) (D := fun ω =>
      (p.1.toNNReal : WithTop ℝ≥0) ≤ energyStop (unitInput X) k ω)
    (R := fun ω => row (frame 1 (unitInput X)) p ω - lineStart μ p)
    (X := fun n ω => ⟪probe n p,N 1 ω⟫_ℝ)
    (G := lr 1 (act B b) V p)
    (H := fun n z => mean n p (fun q => lr 1 (act B b) V q z))
    (he hs) hi' hp ?_
  intro n
  exact probe_read (d := d) (N := N) (p := p) hb pb px j ht n hs.1 (hm' n p)

end Unified.Local20.DC30
end
#check Unified.Local20.DC30.probe_read
#print axioms Unified.Local20.DC30.probe_read
#check Unified.Local20.DC30.clipped_raw
#print axioms Unified.Local20.DC30.clipped_raw
