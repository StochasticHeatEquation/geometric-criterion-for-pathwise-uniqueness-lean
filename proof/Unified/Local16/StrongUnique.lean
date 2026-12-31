import Unified.Local16.StrongEstimate

/- Fixed regularization only. The equations are the two original
weak path objects and the only common datum is the driving noise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Local16.Strong
open ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T R : ℝ≥0} {a γ : ℝ} {μ : FiniteMeasure ℝ}
    {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {d : Driver P F a} {c : Scheme a}

variable {B h : ℝ≥0} {b : Fixed a}

omit m in
theorem contraction {x c : ℝ≥0∞} (hf : x ≠ ∞) (hc : c < 1) (hle : x ≤ c * x) : x = 0 := by
  by_contra hx
  have hp := ENNReal.toReal_pos hx hf
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (ne_top_of_lt hc) hf) hle
  rw [ENNReal.toReal_mul] at hh
  have ht := (ENNReal.toReal_lt_toReal (ne_top_of_lt hc) ENNReal.one_ne_top).mpr hc
  rw [ENNReal.toReal_one] at ht
  exact (not_lt_of_ge hh) ((mul_lt_mul_of_pos_right ht hp).trans_eq (one_mul _))

theorem same_step (x : SchemePath d b.scheme γ μ X u) (y : SchemePath d b.scheme γ μ Y v)
    (ha : 0 < a) (ha' : a ≤ 2) (hTB : T ≤ B) (hl : T ≤ R+h)
    (hs : factor a * b.coeff γ B h < 1)
    (he : ∀ᵐ ω ∂P, Same R u v ω) : ∀ᵐ ω ∂P, Same T u v ω := by
  have h0 := contraction (gap_finite x y T) hs (gap_bound x y ha ha' hTB hl he)
  obtain ⟨_,_,M,j,jr⟩ := original (path_equation x).1 T
  obtain ⟨_,_,N,k,kr⟩ := original (path_equation y).1 T
  have gx : ∀ᵐ ω ∂P, ‖(M-N) T ω‖ₑ = gap u v T ω := by
    filter_upwards [jr,kr] with ω h1 h2 using gap_rep h1 h2
  have hm : Measurable (fun ω => ‖(M-N) T ω‖ₑ) :=
    ((((adapted j).sub (adapted k)) T).mono (F.le T) le_rfl).eNorm
  have hz := (lintegral_eq_zero_iff hm).mp ((lintegral_congr_ae gx).trans h0)
  filter_upwards [gx,hz] with ω hw hh
  have heq := (eLpNorm_eq_zero_iff (by norm_num : (2:ℝ≥0∞) ≠ 0)).mp
    (show gap u v T ω = 0 from hw.symm.trans hh)
  filter_upwards [heq] with z hz using sub_eq_zero.mp hz

omit m in
theorem same_mono {ω : Ω} (h : R ≤ T) (he : Same T u v ω) : Same R u v ω := by
  rw [Same,Conv.spaceTime_eq] at he ⊢
  exact ae_restrict_of_ae_restrict_of_subset
    (preimage_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr h))) he

theorem same_horizon (x : SchemePath d b.scheme γ μ X u) (y : SchemePath d b.scheme γ μ Y v)
    (B : ℝ≥0) : ∀ᵐ ω ∂P, Same B u v ω := by
  have facts : 0 < a ∧ a ≤ 2 := by
    cases d with
    | white => norm_num
    | @marked δ D => exact ⟨zero_lt_one.trans δ.property.1,δ.property.2.le⟩
  obtain ⟨h,hp,hs⟩ := short_lag b facts.1 facts.2 γ B
  have st (n : ℕ) : ∀ᵐ ω ∂P, Same (min B (n*h)) u v ω := by
    induction n with
    | zero => simp [Same,Clock.spaceTime,Filter.EventuallyEq]
    | succ n ih =>
      apply same_step x y facts.1 facts.2 (min_le_left _ _) _ hs ih
      rw [Nat.cast_succ,add_mul,one_mul]
      rcases le_total B (n*h) with h1|h1
      · rw [min_eq_left h1]
        exact (min_le_left _ _).trans le_self_add
      · rw [min_eq_right h1]
        exact min_le_right _ _
  obtain ⟨n,hn⟩ := exists_nat_gt (B/h)
  simpa [min_eq_left ((div_lt_iff₀ hp).mp hn).le] using st n

omit m in
theorem same_left {ω : Ω} (he : ∀ n : ℕ, Same n u v ω) :
    ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      Paths.densityMeasure (u s.toNNReal ω) = Paths.densityMeasure (v s.toNNReal ω) := by
  have hh : (Ioi (0 : ℝ)) = ⋃ n : ℕ, Ioc (0:ℝ) ((n:ℝ≥0):ℝ) := by
    ext t
    constructor
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_gt t
      exact mem_iUnion.mpr ⟨n,ht,by simpa using hn.le⟩
    · intro ht
      obtain ⟨_,h1⟩ := mem_iUnion.mp ht
      exact h1.1
  rw [hh,ae_restrict_iUnion_iff]
  intro n
  filter_upwards [Measure.ae_ae_of_ae_prod (he n)] with s hs
  apply withDensity_congr_ae
  filter_upwards [hs] with z hz
  have h : u s.toNNReal ω z = v s.toNNReal ω z := NNReal.coe_injective hz
  exact congrArg (fun r : ℝ≥0 => (r:ℝ≥0∞)) h

/-- Joint path equality, with one event for all times, and equality of
the predictable representatives in every physical space-time window. -/
theorem pathwise_unique (x : SchemePath d b.scheme γ μ X u)
    (y : SchemePath d b.scheme γ μ Y v) :
    ∀ᵐ ω ∂P, (∀ t, X t ω = Y t ω) ∧ ∀ T, Same T u v ω := by
  have hx := (path_equation x).2.1
  have hy := (path_equation y).2.1
  have hs : ∀ᵐ ω ∂P, ∀ n : ℕ, Same n u v ω :=
    ae_all_iff.mpr fun n => same_horizon x y n
  filter_upwards [hs,hx.cadlag,hy.cadlag,Measure.ae_ae_of_ae_prod hx.leftDensity,
    Measure.ae_ae_of_ae_prod hy.leftDensity] with ω he hc hd hx' hy'
  have heq : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      Function.leftLim (fun t => X t ω) s.toNNReal =
      Function.leftLim (fun t => Y t ω) s.toNNReal := by
    filter_upwards [hx',hy',same_left he] with s h1 h2 h3
    exact FiniteMeasure.toMeasure_injective (h1.trans (h3.trans h2.symm))
  refine ⟨fun t => ?_,fun T => ?_⟩
  · apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    have ct : Continuous (fun ν : FiniteMeasure ℝ => ∫ z, f z ∂ν) :=
      FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id f
    exact le_antisymm (Paths.test_le_of_left_ae hc hd heq ct t)
      (Paths.test_le_of_left_ae hd hc (heq.mono fun _ e => e.symm) ct t)
  · obtain ⟨n,hn⟩ := exists_nat_gt T
    exact same_mono hn.le (he n)

theorem white_unique {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u) (y : WhitePath W b.scheme γ μ Y v) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω :=
  (pathwise_unique (d:=.white W) (b:=b) x y).mono fun _ h => h.1

theorem marked_unique {δ : Stable.Index} {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u) (y : MarkedPath D b.scheme γ μ Y v) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω :=
  (pathwise_unique (d:=.marked D) (b:=b) x y).mono fun _ h => h.1

end Unified.Local16.Strong
