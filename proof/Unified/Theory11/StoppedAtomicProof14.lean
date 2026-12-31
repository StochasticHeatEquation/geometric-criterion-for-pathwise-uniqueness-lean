import Unified.Theory11.StoppedAtomicClock14
import Unified.Theory11.StoppedAtomicHilbert14
import Unified.Theory11.StoppedAtomicMass14
import Unified.Theory11.StoppedAtomicAdapted14
import SHEClosed.Conditional.Stopped

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Tail
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace SHEG14.StoppedSquare
open SHEG14.Noise (Atomic field)
variable {Ω E ι : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Countable ι] [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {b : HilbertBasis ι ℝ E} {H : ℝ≥0 → Ω → ℝ → E} {w : ℝ → ℝ}
    {a : Index} {D : MarkedPRM a P F} {M : ℝ≥0 → Ω → E} {G : Set Ω} {r T : ℝ≥0}

theorem after_coord (j : Atomic b D w H T M) (i : ι) :
    Compensated D (field w (component b H i) r T)
      (fun t ω => Inner.inner ℝ (b i) (increment r M t ω)) := by
  have he : (futureSet r univ).indicator (field w (component b H i) 0 T) =
      field w (component b H i) r T := by
    funext z
    by_cases ht : r < z.2.1
    · have h0 : 0 < z.2.1 := lt_of_le_of_lt bot_le ht
      by_cases hT : z.2.1 ≤ T <;> simp [futureSet,field,indicator,ht,h0,hT]
    · simp [futureSet,field,indicator,ht]
  have hi := (j.2.2 i).after r
  rw [he] at hi
  simpa only [increment,inner_sub_right] using hi

def stopJ (H : ℝ≥0 → Ω → ℝ → E) (M : ℝ≥0 → Ω → E) (r T : ℝ≥0) (l : ℝ) :
    ℝ≥0 → Ω → E := fun t ω =>
  increment r M (min (hit (energy (window r T H)) T (ENNReal.ofReal (l^2)) ω) t) ω

def stopY (H : ℝ≥0 → Ω → ℝ → E) (M : ℝ≥0 → Ω → E) (r T : ℝ≥0) (l : ℝ) :=
  peak (size (stopJ H M r T l)) T

def stopZ (H : ℝ≥0 → Ω → ℝ → E) (M : ℝ≥0 → Ω → E) (r T : ℝ≥0) (l : ℝ) :=
  fun ω => ‖stopJ H M r T l T ω‖ₑ

def StopData (μ : Measure Ω) (X A Y Z : Ω → ℝ≥0∞) (l : ℝ) : Prop :=
  Measurable Y ∧ (∀ᵐ ω ∂μ, A ω < ENNReal.ofReal (l^2) → X ω = Y ω) ∧
  (∫⁻ ω, Y ω ^ (2:ℕ) ∂μ) ≤ 4 * ∫⁻ ω, Z ω ^ (2:ℕ) ∂μ ∧
  (∫⁻ ω, Z ω ^ (2:ℕ) ∂μ) = 2 * ∫⁻ ω, min (A ω) (ENNReal.ofReal (l^2)) ∂μ

/-- True stopped L2 for the same Hilbert-valued selected PRM integral, tested
against every event known at r. Both witnesses are the stopped original
increment process; no replacement process or endpoint-only estimate appears. -/
theorem atomic_stopped_data (j : Atomic b D w H T M) (p : Pred F H)
    (hf : ∀ᵐ ω ∂P, clock 2 r T H ω ≠ ∞)
    (hw : Measurable w) (h2 : (∫⁻ z, ‖w z‖ₑ ^ (2:ℕ) ∂marks a) = 2)
    (hG : MeasurableSet[F r] G) (l : ℝ) (hl : 0 < l) :
    StopData (P.restrict G) (maximum r T M) (clock 2 r T H)
      (stopY H M r T l) (stopZ H M r T l) l := by
  let d := ENNReal.ofReal (l^2)
  let A := energy (window r T H)
  let τ := hit A T d
  let N := increment r M
  let J : ℝ≥0 → Ω → E := fun t ω => N (min (τ ω) t) ω
  let Q : ℝ≥0 → Ω → E := fun t => G.indicator (J t)
  let Y := peak (size J) T
  let Z := fun ω => ‖J T ω‖ₑ
  have hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) :=
    hit_stop (norm_energy_adapted (window_pred p)) (detect_mono (energy_mono _)) T d
  have hτT (ω : Ω) : τ ω ≤ T := hit_le ..
  have hN := increment_adapted j.1 r
  have hcN := increment_cadlag j.2.1 r
  have hJ : Adapted F J := stopped_adapted hN hcN hτ
  have hcJ (ω : Ω) : IsCadlag (fun t => J t ω) := cadlag_min (hcN ω) (τ ω)
  have hQ : Adapted F Q := by
    intro t
    by_cases ht : t ≤ r
    · have he : Q t = 0 := by
        funext ω
        have hz : N (min (τ ω) t) ω = 0 := by
          simp [N,increment,min_eq_right ((min_le_right ..).trans ht)]
        by_cases h : ω ∈ G <;> simp [Q,J,h,hz]
      rw [he]
      exact measurable_const
    · exact (hJ t).indicator (F.mono (le_of_not_ge ht) _ hG)
  have hcQ (ω : Ω) : IsCadlag (fun t => Q t ω) := by
    by_cases h : ω ∈ G
    · simpa only [Q,indicator_of_mem h] using hcJ ω
    · simp only [Q,indicator_of_notMem h]
      exact IsCadlag.const
  let f := fun i => field w (component b H i) r T
  let f0 := fun i => f i - (later τ).indicator (f i)
  let g := fun i => (G ×ˢ (univ : Set Point)).indicator (f0 i)
  have hbefore (i : ι) : Compensated D (f0 i) (fun t ω => Inner.inner ℝ (b i) (J t ω)) :=
    before_stop (after_coord (r:=r) j i) hτ
  have hzero (i : ι) (z : Ω × Point) (hz : z.2.1 ≤ r ∨ T < z.2.1) : f0 i z = 0 := by
    have hn : z.2.1 ∉ Ioc r T := fun hh => hz.elim (fun h => h.not_gt hh.1) (fun h => h.not_ge hh.2)
    by_cases h : z ∈ later τ
    · simp [f0,f,h,field,hn]
    · simp [f0,f,h,field,hn]
  have hp (i : ι) : MarkedPredictable F (g i) :=
    mask_pred (hbefore i).predictable hG (fun z hz => hzero i z (Or.inl hz))
  have hs (i : ι) (z : Ω × Point) (hz : z.2.1 = 0 ∨ T < z.2.1) : g i z = 0 := by
    have hh : z.2.1 ≤ r ∨ T < z.2.1 := by
      rcases hz with h|h
      · left; rw [h]; exact bot_le
      · exact Or.inr h
    have h := hzero i z hh
    by_cases hG' : z ∈ G ×ˢ (univ : Set Point) <;> simp [g,hG',h]
  have hi (i : ι) : IsIntegral D (fun ω q => g i (ω,q))
      (fun t ω => Inner.inner ℝ (b i) (Q t ω)) := by
    have hh := (hbefore i).isIntegral.mask G
    have he : (fun t ω => G.indicator (fun ω => Inner.inner ℝ (b i) (J t ω)) ω) =
        (fun t ω => Inner.inner ℝ (b i) (Q t ω)) := by
      funext t ω
      by_cases h : ω ∈ G <;> simp [Q,h]
    rw [he] at hh
    exact hh
  have hpoint (ω : Ω) :
      (∫⁻ q, ∑' i, ‖g i (ω,q)‖ₑ ^ (2:ℕ) ∂intensity a) =
        G.indicator (fun ω => 2 * clock 2 r (τ ω) H ω) ω := by
    by_cases h : ω ∈ G
    · rw [indicator_of_mem h,← vector_mass p hw h2 ω r (τ ω)]
      apply lintegral_congr
      intro q
      rw [parseval_e b]
      congr 1
      funext i
      rw [show g i (ω,q) = Inner.inner ℝ (b i) (vectorField w H r (τ ω) (ω,q)) from by
        simpa only [g,f0,f,indicator_of_mem h] using field_cut_eq (w:=w) (H:=H) (r:=r) (G:=G) hτT b i (ω,q)]
    · have hz (i : ι) (q : Point) : g i (ω,q) = 0 :=
        indicator_of_notMem (s:=G ×ˢ (univ : Set Point)) (fun hh => h hh.1) (f0 i)
      simp [hz,h]
  have hclock : ∀ᵐ ω ∂P, clock 2 r (τ ω) H ω = min (clock 2 r T H ω) d :=
    clock_hit_exact p hf d
  have hmass : (∫⁻ z, ∑' i, ‖g i z‖ₑ ^ (2:ℕ) ∂P.prod (intensity a)) =
      2 * ∫⁻ ω in G, min (clock 2 r T H ω) d ∂P := by
    have hm : Measurable (fun z => ∑' i, ‖g i z‖ₑ ^ (2:ℕ)) :=
      Measurable.tsum (fun i => (hp i).measurable.eNorm.pow_const 2)
    rw [lintegral_prod _ hm.aemeasurable]
    simp_rw [hpoint]
    rw [lintegral_indicator (F.le r _ hG),← lintegral_const_mul' _ _ (by norm_num)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hclock] with ω h
    rw [h]
  have hfin : (∫⁻ z, ∑' i, ‖g i z‖ₑ ^ (2:ℕ) ∂P.prod (intensity a)) < ∞ := by
    rw [hmass]
    apply ENNReal.mul_lt_top (by norm_num)
    refine lt_of_le_of_lt (lintegral_mono (fun ω => min_le_right ..)) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hfg (i : ι) : MemLp (g i) 2 (P.prod (intensity a)) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      ((hp i).measurable.aestronglyMeasurable)]
    simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
    exact (lintegral_mono (fun z => ENNReal.le_tsum i)).trans_lt hfin
  have hpeak := hilbert_peak_square (b:=b) hQ
    (fun i ω => (hcQ ω).continuous_comp (continuous_const.inner continuous_id))
    hi hp hfg hs
  have hterminal := hilbert_terminal_square (b:=b) hi hp hfg hQ hs
  have hmaskY : (fun ω => peak (size Q) T ω ^ (2:ℕ)) = G.indicator (fun ω => Y ω ^ (2:ℕ)) := by
    funext ω
    by_cases h : ω ∈ G <;> simp [Q,Y,peak,size,h]
  have hmaskZ : (fun ω => ‖Q T ω‖ₑ ^ (2:ℕ)) = G.indicator (fun ω => Z ω ^ (2:ℕ)) := by
    funext ω
    by_cases h : ω ∈ G <;> simp [Q,Z,h]
  rw [hmaskY,hmaskZ,lintegral_indicator (F.le r _ hG),lintegral_indicator (F.le r _ hG)] at hpeak
  rw [hmaskZ,lintegral_indicator (F.le r _ hG),hmass] at hterminal
  refine ⟨peak_meas_cadlag hJ hcJ T,ae_of_all _ (fun ω h => ?_),hpeak,hterminal⟩
  have ha : A T ω = clock 2 r T H ω := by
    change energy (window r T H) T ω = _
    rw [energy_window,clock_two]
  have hAT : A T ω ≤ d := by rw [ha]; exact h.le
  have hτeq : τ ω = T := le_antisymm (hτT _) (le_of_not_gt fun hh => by
    obtain ⟨s,hs,hb⟩ := (hit_lt (X:=A) (ω:=ω) (b:=d) le_rfl).mp hh
    exact hb.not_ge ((energy_mono _ ω hs.le).trans hAT))
  change maximum r T M ω = Y ω
  rw [maximum_eq_peak]
  simp only [Y,J,hτeq,peak,size]
  apply iSup_congr
  intro t
  apply iSup_congr
  intro ht
  rw [min_eq_right ht]
theorem atomic_stopped_L2 (j : Atomic b D w H T M) (p : Pred F H)
    (hf : ∀ᵐ ω ∂P, clock 2 r T H ω ≠ ∞)
    (hw : Measurable w) (h2 : (∫⁻ z, ‖w z‖ₑ ^ (2:ℕ) ∂marks a) = 2)
    (hG : MeasurableSet[F r] G) :
    SHEClosed.Conditional.StoppedL2 (P.restrict G) (maximum r T M) (clock 2 r T H) := by
  intro l hl
  exact ⟨stopY H M r T l,stopZ H M r T l,atomic_stopped_data j p hf hw h2 hG l hl⟩

end SHEG14.StoppedSquare
#print axioms SHEG14.StoppedSquare.after_coord
#print axioms SHEG14.StoppedSquare.atomic_stopped_data
#print axioms SHEG14.StoppedSquare.atomic_stopped_L2
