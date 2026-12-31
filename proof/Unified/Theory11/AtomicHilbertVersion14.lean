import Unified.Theory11.AtomicHilbertError14
import Unified.Theory11.AtomicHilbertSection14

/- Agreement for all times when the physical input is changed on a
   space-time null set. Separate probability spaces may be used at
   different sequence indices in the convergence statement. -/
noncomputable section
open MeasureTheory Filter Set Unified.Stable Unified.Tail Unified.Theory11
open SHEClosed.Actual.Limit
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace SHEG14.Selected

variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {N : Ω → Measure Point} {T : ℝ≥0}

def canonical [Zero E] (T : ℝ≥0) (M : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) :=
  if t = 0 then 0 else M (min t T) ω

theorem cut_piece (ν : Measure Point) [SigmaFinite ν] (μ : Measure Point)
    (f : ℝ≥0 → ℝ → ℝ) (T : ℝ≥0) (k : ℕ) (t : ℝ≥0) :
    (∫ q in {q : Point | q.1 ≤ t}, piece ν k (marksRead f T) q ∂μ) =
      if t = 0 then 0 else
        ∫ q in {q : Point | q.1 ≤ min t T}, piece ν k (marksRead f T) q ∂μ := by
  have hm (s : ℝ≥0) : MeasurableSet {q : Point | q.1 ≤ s} :=
    measurableSet_le measurable_fst measurable_const
  have hz (q : Point) (h : q.1 ∉ Ioc (0:ℝ≥0) T) :
      piece ν k (marksRead f T) q = 0 := by
    by_cases hw : q ∈ spanningSets ν k <;> simp [piece,marksRead,h,hw]
  by_cases ht : t = 0
  · rw [if_pos ht]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro q hq
    have h : q.1 ≤ 0 := ht ▸ (show q.1 ≤ t from hq)
    exact hz q fun hx => not_lt_of_ge h hx.1
  · rw [if_neg ht,← integral_indicator (hm t),← integral_indicator (hm (min t T))]
    apply integral_congr_ae
    filter_upwards with q
    by_cases h : q.1 ∈ Ioc (0:ℝ≥0) T
    · simp only [indicator,mem_setOf_eq,le_min_iff,h.2,and_true]
    · simp [indicator,hz q h]

theorem UCP.canonical {f : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (h : UCP n P N (fun ω => marksRead (f ω) T) I) :
    UCP n P N (fun ω => marksRead (f ω) T) (Selected.canonical T I) := by
  intro R ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h R ε hε)
    (fun _ => bot_le) ?_
  intro k
  apply measure_mono
  rintro ω ⟨t,ht,hx⟩
  unfold compensatedPiece Selected.canonical at hx
  rw [cut_piece _ _ _ _ _ t,cut_piece _ _ _ _ _ t] at hx
  by_cases h0 : t = 0
  · simp [h0,not_lt.mpr hε.le] at hx
  · rw [if_neg h0,if_neg h0,if_neg h0] at hx
    exact ⟨min t T,(min_le_left ..).trans ht,hx⟩

variable {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {b : HilbertBasis ι ℝ E} {M J : ℝ≥0 → Ω → E}
    {H K : ℝ≥0 → Ω → ℝ → E}

theorem HilbertRead.canonical (u : HilbertRead n P N b H T M) :
    HilbertRead n P N b H T (Selected.canonical T M) := by
  intro i
  have h := UCP.canonical (f:=fun ω s y => component b H i s ω y) (u i)
  refine h.change (EventuallyEq.refl _ _) (ae_of_all _ fun ω t => ?_)
  by_cases ht : t = 0 <;> simp [Selected.canonical,ht]

variable [Countable ι] [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {a : Index} {D : MarkedPRM a P F}
    {hn : 0 < n}

theorem clock_null (p : Pred F H) (q : Pred F K)
    (f : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (g : ∀ᵐ ω ∂P, clock 2 0 T K ω ≠ ∞)
    (u : HilbertRead n P (noise D hn) b H T M)
    (v : HilbertRead n P (noise D hn) b K T J)
    (hz : ∀ᵐ ω ∂P, clock 2 0 T (H-K) ω = 0) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = J t ω := by
  obtain ⟨A,j,ha,_,hu⟩ := (construct b D hn p f).2
  obtain ⟨B,k,hb,_,hv⟩ := (construct b D hn q g).2
  have hA := hu _ ha.canonical
  have hB := hv _ hb.canonical
  have h0 : ∀ᵐ ω ∂P, (A-B) 0 ω = 0 := by
    filter_upwards [hA,hB] with ω he he'
    simp only [Pi.sub_apply,he 0,he' 0,canonical,if_true,sub_zero]
  have jsub := Noise.difference j k
  have pq : Pred F (H-K) := Measurable.sub p q
  have hm := maximum_meas jsub.1 jsub.2.1 0 T
  have h := atomic_hilbert_clock_maximum jsub pq (r:=0) (G:=univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  have hle : (∫⁻ ω, maximum 0 T (A-B) ω ∂P) ≤ 0 := by
    refine h.trans ?_
    have hpow : (fun ω => clock 2 0 T (H-K) ω ^ ((1:ℝ)/2)) =ᵐ[P] fun _ => 0 := by
      filter_upwards [hz] with ω he
      rw [he,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)]
    rw [lintegral_congr_ae hpow,lintegral_zero,mul_zero]
  filter_upwards [equal_on_horizon h0 hm hle,hA,hB,hu M u,hv J v] with ω he eA eB hM hJ t
  rw [← hM t,← hJ t,eA t,eB t]
  by_cases ht : t = 0 <;> simp [canonical,ht,he (min t T) (min_le_right ..)]

theorem change_input (p : Pred F H) (q : Pred F K)
    (f : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (g : ∀ᵐ ω ∂P, clock 2 0 T K ω ≠ ∞)
    (u : HilbertRead n P (noise D hn) b H T M)
    (v : HilbertRead n P (noise D hn) b K T J)
    (e : ∀ᵐ ω ∂P, ∀ᵐ z : ℝ × ℝ ∂Unified.Clock.spaceTime T,
      H z.1.toNNReal ω z.2 = K z.1.toNNReal ω z.2) : ∀ᵐ ω ∂P, ∀ t, M t ω = J t ω := by
  apply clock_null p q f g u v
  have pq : Pred F (H-K) := Measurable.sub p q
  filter_upwards [e] with ω he
  rw [prod_clock pq]
  refine (lintegral_congr_ae (g:=fun _ => (0:ℝ≥0∞)) ?_).trans lintegral_zero_fun
  filter_upwards [he] with z hz
  simp [hz]

theorem replacement_limit {X : ℕ → Type*} [mx : ∀ k, MeasurableSpace (X k)]
    {R : ∀ k, Measure (X k)} [∀ k, IsProbabilityMeasure (R k)]
    {G : ∀ k, Filtration ℝ≥0 (mx k)} [∀ k, (G k).IsComplete (R k)] [∀ k, (G k).IsRightContinuous]
    {α : ℕ → Index} {L : ∀ k, MarkedPRM (α k) (R k) (G k)}
    {s : ℕ → ℕ} {hs : ∀ k, 0 < s k}
    {A B : ∀ k, ℝ≥0 → X k → ℝ → E} {V W : ∀ k, ℝ≥0 → X k → E}
    {r : ℝ≥0} (p : ∀ k, Pred (G k) (A k)) (q : ∀ k, Pred (G k) (B k))
    (f : ∀ k, ∀ᵐ ω ∂R k, clock 2 0 T (A k) ω ≠ ∞)
    (g : ∀ k, ∀ᵐ ω ∂R k, clock 2 0 T (B k) ω ≠ ∞)
    (u : ∀ k, HilbertRead (s k) (R k) (noise (L k) (hs k)) b (A k) T (V k))
    (v : ∀ k, HilbertRead (s k) (R k) (noise (L k) (hs k)) b (B k) T (W k))
    (h : ∀ d : ℝ≥0∞, 0 < d →
      Tendsto (fun k => R k {ω | d < clock 2 r T (A k - B k) ω}) atTop (𝓝 0))
    {l : ℝ} (hl : 0 < l) :
    Tendsto (fun k => R k {ω | ENNReal.ofReal l < maximum r T (V k - W k) ω}) atTop (𝓝 0) := by
  exact Noise.risk_limit (L:=ENNReal.ofReal (l^2))
    (R:=fun k d => R k {ω | d < clock 2 r T (A k - B k) ω})
    (ENNReal.ofReal_pos.mpr (pow_pos hl 2)).ne'
    (fun k d => replaced (r:=r) (p k) (q k) (f k) (g k) (u k) (v k) hl d) h

end SHEG14.Selected
