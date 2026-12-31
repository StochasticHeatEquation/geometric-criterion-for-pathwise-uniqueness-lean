import Unified.Theory11.AtomicHilbertDriver14
import Unified.TailResidual

/- Same physical driver on the same probability space. HilbertRead uses
   just the sums on this driver and does not ask for a chosen cadlag
   version. The estimates and the replacement are transferred to that
   very representative, including the original filtration. -/
noncomputable section
open MeasureTheory Set Filter Unified.Stable Unified.Tail Unified.Theory11
open SHEClosed.Actual.Limit
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace SHEG14.Selected

variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {N L : Ω → Measure Point} {r T : ℝ≥0}

theorem UCP.change {f : Ω → Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}
    (h : UCP n P N f I) (e : N =ᵐ[P] L) (u : ∀ᵐ ω ∂P, ∀ t, I t ω = J t ω) :
    UCP n P L f J := by
  intro R ε hε
  refine (h R ε hε).congr' (Eventually.of_forall fun k => ?_)
  apply measure_congr
  filter_upwards [e,u] with ω he hu
  simp only [mem_setOf_eq,he,hu]

variable [NormedAddCommGroup E] {A B M J : ℝ≥0 → Ω → E}
    {H K : ℝ≥0 → Ω → ℝ → E}

theorem maximum_ae (h : ∀ᵐ ω ∂P, ∀ t, A t ω = M t ω) (r T : ℝ≥0) :
    maximum r T A =ᵐ[P] maximum r T M := by
  filter_upwards [h] with ω he
  simp only [maximum,he]

theorem sub_ae (h : ∀ᵐ ω ∂P, ∀ t, A t ω = M t ω)
    (k : ∀ᵐ ω ∂P, ∀ t, B t ω = J t ω) :
    ∀ᵐ ω ∂P, ∀ t, (A-B) t ω = (M-J) t ω := by
  filter_upwards [h,k] with ω he hf t
  simp only [Pi.sub_apply,he,hf]

theorem equal_on_horizon (h : ∀ᵐ ω ∂P, (M-J) 0 ω = 0)
    (hm : Measurable (maximum 0 T (M-J)))
    (hu : (∫⁻ ω, maximum 0 T (M-J) ω ∂P) ≤ 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, M t ω = J t ω := by
  have z := (lintegral_eq_zero_iff hm).mp (le_bot_iff.mp hu)
  filter_upwards [h,z] with ω h0 he t ht
  have hh : ‖(M-J) t ω - (M-J) 0 ω‖ₑ ≤ maximum 0 T (M-J) ω := by
    refine le_iSup₂_of_le (t:ℝ) ⟨?_,NNReal.coe_le_coe.mpr ht⟩ ?_
    · exact NNReal.coe_le_coe.mpr bot_le
    · simp
  rw [h0,sub_zero,he] at hh
  exact sub_eq_zero.mp (eNorm_eq_zero.mp (le_bot_iff.mp hh))

theorem estimates_ae {F : Filtration ℝ≥0 m}
    (e : ∀ᵐ ω ∂P, ∀ t, A t ω = M t ω)
    (h : Noise.Estimates P F A H T 2 1 6400) : Noise.Estimates P F M H T 2 1 6400 := by
  constructor
  · refine le_trans (lintegral_mono_ae ?_) h.1
    filter_upwards [e] with ω he
    simp only [he,le_refl]
  · intro r hr
    have eq := condLExp_congr_ae (mΩ:=F r) ((maximum_ae e r T).pow_const (1:ℝ))
    filter_upwards [h.2 r hr,eq] with ω hw he
    exact he.symm.le.trans hw

variable {ι : Type*} [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {b : HilbertBasis ι ℝ E}

theorem HilbertRead.change (h : HilbertRead n P N b H T M) (e : N =ᵐ[P] L)
    (u : ∀ᵐ ω ∂P, ∀ t, M t ω = J t ω) : HilbertRead n P L b H T J := by
  intro i
  exact (h i).change e (u.mono fun ω hu t => congrArg (inner ℝ (b i)) (hu t))

variable [Countable ι] [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {a : Index} {D : MarkedPRM a P F}
    {hn : 0 < n}

theorem construct (b : HilbertBasis ι ℝ E) (D : MarkedPRM a P F) (hn : 0 < n)
    (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) :
    Law n P F (noise D hn) (count D hn) ∧
    ∃ A, Noise.Atomic b D (weight (atomic a hn)) H T A ∧
      HilbertRead n P (noise D hn) b H T A ∧
      Noise.Estimates P F A H T 2 1 6400 ∧
      ∀ J, HilbertRead n P (noise D hn) b H T J → ∀ᵐ ω ∂P, ∀ t, A t ω = J t ω := by
  obtain ⟨A,j,he⟩ := atomic_hilbert_integral b D hn p hf
  have hr := hilbert_original j p
  refine ⟨real_law D hn,A,j,hr.1,?_,hr.2⟩
  have hC : ENNReal.ofReal (stableConst 3200 2 1) = 6400 := by norm_num [stableConst]
  rwa [hC] at he

/-- Any physical UCP representative, with no extra path or moment
    assumptions, satisfies the same unconditional and conditional tests. -/
theorem original_estimates (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞)
    (u : HilbertRead n P (noise D hn) b H T M) :
    Noise.Estimates P F M H T 2 1 6400 := by
  obtain ⟨A,_,_,h,ha⟩ := (construct b D hn p hf).2
  have e := ha M u
  exact estimates_ae e h

theorem same_driver (p : Pred F H) (q : Pred F K)
    (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (kf : ∀ᵐ ω ∂P, clock 2 0 T K ω ≠ ∞)
    (u : HilbertRead n P (noise D hn) b H T M)
    (v : HilbertRead n P (noise D hn) b K T J) :
    HilbertRead n P (noise D hn) b (H-K) T (M-J) ∧
    Noise.Estimates P F (M-J) (H-K) T 2 1 6400 ∧
    ∀ r : ℝ≥0, ∀ G, MeasurableSet[F r] G → ∀ l : ℝ, 0 < l →
      P (G ∩ {ω | ENNReal.ofReal l < maximum r T (M-J) ω}) ≤
        3200 * ∫⁻ ω in G, min 1 (clock 2 r T (H-K) ω / ENNReal.ofReal (l^2)) ∂P := by
  obtain ⟨A,j,_,_,hu⟩ := (construct b D hn p hf).2
  obtain ⟨B,k,_,_,hv⟩ := (construct b D hn q kf).2
  have e := sub_ae (hu M u) (hv J v)
  have pq : Pred F (H-K) := Measurable.sub p q
  have sub := Noise.difference j k
  refine ⟨(hilbert_original sub pq).1.change (EventuallyEq.refl _ _) e,?_,?_⟩
  · obtain ⟨hw,h2⟩ := Noise.atomic_second hn a
    have h := Noise.atomic_estimates sub pq hw h2
    have hC : ENNReal.ofReal (stableConst 3200 2 1) = 6400 := by norm_num [stableConst]
    rw [hC] at h
    exact estimates_ae e h
  · intro r G hG l hl
    refine (measure_mono_ae ?_).trans (atomic_hilbert_replacement j k p q hG hl)
    filter_upwards [maximum_ae e r T] with ω he
    intro hw
    simpa only [mem_inter_iff,mem_setOf_eq,he] using hw

theorem replaced (p : Pred F H) (q : Pred F K)
    (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (kf : ∀ᵐ ω ∂P, clock 2 0 T K ω ≠ ∞)
    (u : HilbertRead n P (noise D hn) b H T M)
    (v : HilbertRead n P (noise D hn) b K T J) {l : ℝ} (hl : 0 < l) (d : ℝ≥0∞) :
    P {ω | ENNReal.ofReal l < maximum r T (M-J) ω} ≤
      3200 * (d / ENNReal.ofReal (l^2) + P {ω | d < clock 2 r T (H-K) ω}) := by
  have pq : Pred F (H-K) := Measurable.sub p q
  have h := (same_driver p q hf kf u v).2.2 r univ MeasurableSet.univ l hl
  rw [univ_inter,Measure.restrict_univ] at h
  exact h.trans (mul_le_mul_right (Noise.clipped (pq.clock 2 r T) _ d) _)

end SHEG14.Selected
