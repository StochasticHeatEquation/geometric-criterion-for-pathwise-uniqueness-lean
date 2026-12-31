import Unified.DotTakeover.Group13BackMeasure

/- Recover the actual strip after r by short-restart test duality.
   The input is zero through the cut, including the cut itself. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Stable Unified.Tail Unified.Local17.Backward
open Unified.Local17.ShortRestart Unified.Local16.ClockRoot
open Group13.Absorbing
open SHEClosed.Actual (amplitude amplitude_le)
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal Unified.Conv RealInnerProductSpace
noncomputable section
namespace Group13.Back

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u b : Paths.Field Ω}
    {μ : FiniteMeasure ℝ} {a γ x : ℝ} {r : ℝ≥0}

variable {M : ℝ≥0 → Ω → Conv.Space}

theorem identify
    (hi : ∀ᵐ w ∂P, Integrable (Conv.field 1 u w) volume)
    (he : ∀ G : Mild.Source, ∀ᵐ w ∂P, (∫ s in Ioc (r:ℝ) (↑(1:ℝ≥0) : ℝ), G.observe u w s) =
      inner ℝ (Conv.test G) (initialPart 1 r (X r w) + M 1 w)) :
    Restart P X u r M := by
  unfold Restart
  filter_upwards [identify_space (X := X) (M := M) (r := r) hi he] with w hw
  filter_upwards [hw,Lp.coeFn_add (initialPart 1 r (X r w)) (M 1 w),
    initial_ae 1 r (X r w)] with p hp hh hi' h₁ h₂
  have h₂' : p.1 < ((1:ℝ≥0):ℝ) := by simpa only [NNReal.coe_one] using h₂
  have he' : density r 1 u w p = (u p.1.toNNReal w p.2 : ℝ) :=
    indicator_of_mem (show p ∈ Prod.fst ⁻¹' Ioc (r:ℝ) ((1:ℝ≥0):ℝ) from ⟨h₁,h₂'.le⟩) _
  rw [← he',hp,hh,Pi.add_apply,hi' h₁ h₂']

omit m in
theorem g_mask (r : ℝ≥0) (b : Paths.Field Ω) (f : Mild.Test) :
    Gaussian.integrand 1 (after r b) f = Gaussian.integrand 1 b (tailTest r f) := by
  funext s w y
  by_cases hs : r < s <;> simp [Gaussian.integrand,after,tailTest,hs]

omit m in
theorem j_mask (r : ℝ≥0) (b : Paths.Field Ω) (f : Mild.Test) :
    timeMarkField 1 (after r b) f = timeMarkField 1 b (tailTest r f) := by
  funext z
  by_cases hs : r < z.2.1 <;> simp [timeMarkField,after,tailTest,hs]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {Z : WhiteNoise P F} {δ : Index} {D : MarkedPRM δ P F}
    {d : Driver P F a} {c : Scheme a}

theorem white_restart (data : Paths.WeakData P F 2 μ X u)
    (h : Gaussian.RootInput Z 1 μ X b)
    (hi : ∀ᵐ w ∂P, Integrable (Conv.field 1 u w) volume)
    {hf : ∀ᵐ w ∂P, clock 2 0 1 (Conv.integrand 1 1 (after r b)) w ≠ ∞}
    (j : Walsh Z Conv.basis (Conv.integrand_pred (after_pred h.predictable r) 1 1) hf M) :
    Restart P X u r M := by
  apply identify hi
  intro G
  obtain ⟨J,op,hJ⟩ := h.operator 1
  obtain ⟨hg,hd⟩ := Unified.Local17.ShortRestart.duality op data.cadlag data.initial
    (Mild.weak_pair_root data 1) G r
  obtain ⟨p,l,he⟩ := hJ _ hg
  have hj := j.scalarize (Conv.test G)
  rw [Conv.integrand_pair,g_mask] at hj
  obtain ⟨p',l',hy⟩ := hj
  filter_upwards [hd,he,hy] with w hw he' hy'
  rw [hw,he',inner_add_right,initial_pair,hy' 1] <;> rfl

theorem jump_restart (data : Paths.WeakData P F δ.val μ X u)
    (h : Stable.RootInput D 1 μ X b)
    (hi : ∀ᵐ w ∂P, Integrable (Conv.field 1 u w) volume)
    (hf : ∀ᵐ w ∂P, clock δ.val 0 1 (Conv.integrand 1 1 (after r b)) w ≠ ∞)
    (j : Jump Conv.basis D (Conv.integrand 1 1 (after r b)) 0 1 univ M) :
    Restart P X u r M := by
  apply identify hi
  intro G
  obtain ⟨J,op,hJ⟩ := h.operator 1
  obtain ⟨hg,hd⟩ := Unified.Local17.ShortRestart.duality op data.cadlag data.initial
    (Mild.weak_pair_root data 1) G r
  obtain ⟨I,hi',he⟩ := hJ _ hg
  have hj := j.scalarize (Conv.integrand_pred (after_pred h.predictable r) 1 1)
    MeasurableSet.univ hf (Conv.test G)
  rw [Conv.jump_field,j_mask] at hj
  filter_upwards [hd,he,hi'.unique hj] with w hw he' hy'
  rw [hw,he',hy' 1,inner_add_right,initial_pair] <;> rfl

section Cut
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} [Countable ι] {B : HilbertBasis ι ℝ E}
    {H : ℝ≥0 → Ω → ℝ → E} {N : ℝ≥0 → Ω → E}

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] m in
theorem unit_zero (a x : ℝ) (u : Paths.Field Ω) (n : ℕ) (r : ℝ≥0) (s : ℝ≥0)
    (h : s ≤ r) (w : Ω) (y : ℝ) :
    unitInput a 1 x (after r u) n s w y = 0 := by
  simp [unitInput,Conv.integrand,after,not_lt.mpr h]

-- Rewrite the coordinate integrand before comparing the dependent proofs
-- of predictability and local square integrability.
theorem integral_eq {U V : ℝ≥0 → Ω → ℝ → ℝ}
    {p : PredictableField F U} {l : LocallySquareIntegrable P U}
    {q : PredictableField F V} {k : LocallySquareIntegrable P V} (h : U = V) :
    localIntegral Z p l = localIntegral Z q k := by
  subst V
  rfl

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] m in
theorem clock_le (a : ℝ) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (w : Ω) :
    clock a r 1 H w ≤ clock a 0 1 H w := by
  unfold clock
  rw [NNReal.coe_zero]
  exact lintegral_mono_set (Ioc_subset_Ioc r.coe_nonneg le_rfl)

theorem cut_finite {r : ℝ≥0} (hf : ∀ᵐ w ∂P, clock a 0 1 H w ≠ ∞) :
    ∀ᵐ w ∂P, clock a r 1 H w ≠ ∞ := by
  filter_upwards [hf] with w hw using ne_top_of_le_ne_top hw (clock_le ..)

theorem white_cut {p : Pred F H} {hf : ∀ᵐ w ∂P, clock 2 0 1 H w ≠ ∞}
    (j : Walsh Z B p hf N) (hz : ∀ s ≤ r, ∀ w y, H s w y = 0) :
    Walsh Z B p (cut_finite (r := r) hf) N := by
  refine ⟨j.1,j.2.1,?_⟩
  filter_upwards [j.2.2] with w hw i t
  have h : window 0 1 (component B H i) = window r 1 (component B H i) := by
    funext s z y
    by_cases hs : r < s
    · have hs' := (show 0 ≤ r from bot_le).trans_lt hs
      simp [window,hs,hs']
    · simp [window,component,hz s (le_of_not_gt hs),hs]
  rw [hw i t,gaussCoord,gaussCoord,integral_eq (Z := Z)
    (p := (component_pred B p i).timeWindow 0 1) (l := gaussCoord_local B hf i)
    (q := (component_pred B p i).timeWindow r 1) (k := gaussCoord_local B (cut_finite (r := r) hf) i) h]

theorem jump_cut (j : Jump B D H 0 1 univ N)
    (hz : ∀ s ≤ r, ∀ w y, H s w y = 0) :
    Jump B D H r 1 univ N := by
  refine ⟨j.1,j.2.1,fun i => ?_⟩
  have h : markedSlice (fun w s y => component B H i s w y) 0 1 univ =
      markedSlice (fun w s y => component B H i s w y) r 1 univ := by
    funext z
    rcases z with ⟨w,s,y,v⟩
    by_cases hs : r < s
    · have hs' := (show 0 ≤ r from bot_le).trans_lt hs
      simp [markedSlice,indicator,hs,hs']
    · simp [markedSlice,indicator,component,hz s (le_of_not_gt hs),hs]
  rw [← h]
  exact j.2.2 i

end Cut
end Group13.Back
#check Group13.Back.white_restart
#check Group13.Back.jump_restart
#print axioms Group13.Back.white_cut
#print axioms Group13.Back.jump_cut
#print axioms Group13.Back.white_restart
#print axioms Group13.Back.jump_restart
