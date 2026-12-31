import Unified.DotTakeover.Ancestor.BiasedGridTail
import Unified.Local16.Projection

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.TerminalInterval
open Unified.Local17.Physical (powerIndex)
open SHEUnified.Group12.Count (count mass_exp)
open scoped NNReal ENNReal
namespace Unified.AncestorGridTail
universe v w

/-- The exact strict count event in the weighted high-count lemma. -/
def highBad {S : Type*} (C : ℝ) (V : ℕ → S → ℝ) (N : ℕ) : Set S :=
  {e | (N:ℝ)/8 < count C V N e}

theorem highBad_meas {S : Type*} [m : MeasurableSpace S] {V : ℕ → S → ℝ}
    (C : ℝ) {N : ℕ} (hV : ∀ j, 3 ≤ j → j ≤ N → Measurable (V j)) :
    MeasurableSet (highBad C V N) := by
  have hI : Finset.Ico 3 (N+1) = Finset.Icc 3 N := by ext j; simp
  have hmass := SHEUnified.Group12.Count.mass_meas (G:=fun _ => m) (i:=N+1)
    (fun _ _ _ => le_rfl) hV le_rfl 1 C
  have he : highBad C V N = {e | Real.exp ((N:ℝ)/8) <
      SHEUnified.Group12.Count.mass 1 C V (N+1) e} := by
    ext e
    simp only [highBad,mem_ofPred_eq,mass_exp,hI,mul_one,Real.exp_lt_exp,count]
  rw [he]
  exact measurableSet_lt measurable_const hmass

section Map
variable {Ω : Type v} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {t T : ℝ≥0} {Z : ℝ≥0 → Ω → ℝ}
    {E : Type w} [MeasurableSpace E] {R : Measure E} {r : Ω → E}

/-- Agreement of likelihoods on the information available at t.
    This also works for signed measurable payoffs. -/
theorem bias_integral_eq (mart : Martingale Z F P) (nn : ∀ᵐ ω ∂P, ∀ s, 0 ≤ Z s ω)
    (ht : t ≤ T) {g : Ω → ℝ} (mg : Measurable[F t] g) :
    (∫ ω, g ω ∂Bias.law P Z t) = ∫ ω, g ω ∂Bias.law P Z T := by
  have he : (Bias.law P Z t).trim (F.le t) = (Bias.law P Z T).trim (F.le t) := by
    apply @Measure.ext Ω (F t)
    intro A hA
    rw [trim_measurableSet_eq _ hA,trim_measurableSet_eq _ hA,
      Bias.event mart nn le_rfl hA,Bias.event mart nn ht hA]
  rw [integral_trim (F.le t) mg.stronglyMeasurable,he,
    ← integral_trim (F.le t) mg.stronglyMeasurable]

theorem bias_event_payoff_eq (mart : Martingale Z F P) (nn : ∀ᵐ ω ∂P, ∀ s, 0 ≤ Z s ω)
    (ht : t ≤ T) {A : Set Ω} (ma : MeasurableSet[F t] A)
    {g : Ω → ℝ} (mg : Measurable[F t] g) :
    (∫ ω in A, g ω ∂Bias.law P Z t) = ∫ ω in A, g ω ∂Bias.law P Z T := by
  simpa only [integral_indicator (F.le t _ ma)] using
    bias_integral_eq mart nn ht (mg.indicator ma)

/-- Read a canonical event and payoff through the common record under Q_t.
    Only their pullbacks have to agree with the physical observations. -/
theorem mapped_event_payoff_eq (mart : Martingale Z F P)
    (nn : ∀ᵐ ω ∂P, ∀ s, 0 ≤ Z s ω) (ht : t ≤ T)
    (map : MeasurePreserving r (Bias.law P Z t) R)
    {A : Set Ω} {g : Ω → ℝ} (ma : MeasurableSet[F t] A) (mg : Measurable[F t] g)
    {D : Set E} {f : E → ℝ} (md : MeasurableSet D) (mf : Measurable f)
    (event : ∀ᵐ ω ∂Bias.law P Z t, r ω ∈ D ↔ ω ∈ A)
    (payoff : ∀ᵐ ω ∂Bias.law P Z t, f (r ω) = g ω) :
    (∫ e in D, f e ∂R) = ∫ ω, A.indicator g ω ∂Bias.law P Z T := by
  rw [← integral_indicator md,← map.map_eq,integral_map map.measurable.aemeasurable
    (mf.indicator md).aestronglyMeasurable]
  refine Eq.trans (integral_congr_ae ?_) (bias_integral_eq mart nn ht (mg.indicator ma))
  filter_upwards [event,payoff] with ω hw hp
  by_cases he : ω ∈ A
  · rw [indicator_of_mem (hw.mpr he),indicator_of_mem he,hp]
  · rw [indicator_of_notMem (mt hw.mp he),indicator_of_notMem he]

end Map

section Heights
variable {Ω : Type v} [MeasurableSpace Ω] {Q : Measure Ω}
    {E : Type w} {r : Ω → E} {V : ℕ → E → ℝ} {H : ℕ → Ω → ℝ} {N : ℕ}

/-- Only the heights on the finite grid enter the event. -/
theorem highBad_read (C : ℝ)
    (height : ∀ i, 3 ≤ i → i ≤ N → ∀ᵐ ω ∂Q, V i (r ω) = H i ω) :
    ∀ᵐ ω ∂Q, r ω ∈ highBad C V N ↔ ω ∈ highBad C H N := by
  have all : ∀ᵐ ω ∂Q, ∀ i : ↥(Finset.Icc 3 N), V i (r ω) = H i ω :=
    ae_all_iff.mpr fun i =>
      height _ (Finset.mem_Icc.mp i.property).1 (Finset.mem_Icc.mp i.property).2
  filter_upwards [all] with ω hw
  have he : count C V N (r ω) = count C H N ω := by
    unfold count
    congr 1
    exact Finset.filter_congr fun i hi => by rw [show V i (r ω) = _ from hw ⟨i,hi⟩]
  simp only [highBad,mem_ofPred_eq,he]

end Heights

section Physical
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ δ : ℝ} {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {lo hi : State} {X Y : Paths.Process Ω} {u z : Paths.Field Ω}
    {t : ℝ≥0} {E : Type w} [MeasurableSpace E] {R : Measure E} {r : Ω → E}

/-- This uses the actual mass martingales of the two regularized solutions. -/
theorem physical_ratio (x : SchemePath d b.scheme γ hi X u)
    (yPath : SchemePath d b.scheme γ lo Y z) (δ : ℝ) :
    Martingale (ratio X Y δ) F P := by
  have M := gap_martingale (d:=d) (b:=b) x yPath
  have e : ratio X Y δ = δ⁻¹ • (fun t ω => massDifference X Y ω t) := by
    funext t ω
    simp only [ratio,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rw [e]
  exact M.smul _

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem highBad_at (hy : Adapted F Y) (C : ℝ) (t : ℝ≥0) (y k : ℝ) (N : ℕ) :
    MeasurableSet[F t] (highBad C (U Y t y k) N) := by
  refine @highBad_meas Ω (F t) (U Y t y k) C N ?_
  intro i _ _
  exact (U_meas hy t y k i).mono (F.mono (show cut t i ≤ t from tsub_le_self)) le_rfl

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem W_at (hy : Adapted F Y) (t : ℝ≥0) (y k : ℝ) (N : ℕ) :
    Measurable[F t] (W Y t y k N) := by
  rw [show W Y t y k N = _ from funext (W_pay Y t y k N)]
  exact (pay_meas k (lag N) y).comp (hy t)

theorem weighted_record_eq (x : SchemePath d b.scheme γ hi X u)
    (yPath : SchemePath d b.scheme γ lo Y z)
    (order : lo.toMeasure ≤ hi.toMeasure) (hδ : 0 < δ) (ht : t ≤ 2)
    (map : MeasurePreserving r (Bias.law P (ratio X Y δ) t) R)
    (C y : ℝ) (N : ℕ)
    {D : Set E} {f : E → ℝ} (md : MeasurableSet D) (mf : Measurable f)
    (event : ∀ᵐ ω ∂Bias.law P (ratio X Y δ) t,
      r ω ∈ D ↔ ω ∈ highBad C (U Y t y (powerIndex α γ)) N)
    (payoff : ∀ᵐ ω ∂Bias.law P (ratio X Y δ) t,
      f (r ω) = W Y t y (powerIndex α γ) N ω) :
    (∫ e in D, f e ∂R) =
      ∫ ω, (highBad C (U Y t y (powerIndex α γ)) N).indicator
        (W Y t y (powerIndex α γ) N) ω ∂Bias.law P (ratio X Y δ) 2 := by
  have mart := physical_ratio (d:=d) (b:=b) x yPath δ
  have nn := ratio_nonneg (Strong.pathwise_order (d:=d) (b:=b) yPath x order) hδ
  have hy := (weak_data (d:=d) (b:=b.scheme) yPath).adapted
  exact mapped_event_payoff_eq mart nn ht map (highBad_at hy C t y _ N)
    (W_at hy t y _ N) md mf event payoff

end Physical

/-- Read the original physical inequality directly at time t, with no record
    space or transport premise. -/
theorem weighted_at_time {α γ B : ℝ} (a : RootAux.Admissible α γ) (hB : 0 < B) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
      {δ : ℝ}, 0 < δ → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
      {lo hi : State}, hi.toMeasure = lo.toMeasure + ENNReal.ofReal δ • π₀ →
      ∀ {X Y : Paths.Process Ω} {u z : Paths.Field Ω},
      SchemePath d b.scheme γ hi X u → SchemePath d b.scheme γ lo Y z →
      ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, ∀ N : ℕ, 3 ≤ N →
      let k := powerIndex α γ
      let Qt := Bias.law P (ratio X Y δ) t
      (∫ ω, (highBad C (U Y t y k) N).indicator (W Y t y k N) ω ∂Qt) ≤
        K * 2^N * Real.exp (-B*((N:ℝ)/8 - 1)) := by
  obtain ⟨C,K,hC,hK,H⟩ := weighted_actual.{v} a hB
  refine ⟨C,K,hC,hK,?_⟩
  intro Ω m P pr F cp rc d b δ hδ π₀ hπ lo hi init X Y u z x yPath t ht ht' y N hN k Qt
  have order : lo.toMeasure ≤ hi.toMeasure := by
    rw [init]
    exact Measure.le_add_right le_rfl
  have mart := physical_ratio (d:=d) (b:=b) x yPath δ
  have nn := ratio_nonneg (Strong.pathwise_order (d:=d) (b:=b) yPath x order) hδ
  have hy := (weak_data (d:=d) (b:=b.scheme) yPath).adapted
  have eq := bias_integral_eq mart nn ht'
    ((W_at hy t y k N).indicator (highBad_at hy C t y k N))
  exact eq.trans_le (H (d:=d) (b:=b) (lo:=lo) (hi:=hi)
    hδ π₀ init x yPath t ht ht' y N hN)

/-- The target event may be the canonical highBad definition of another file.
    It suffices to identify it and the payoff almost surely under the t-tilt. -/
theorem weighted_canonical {α γ B : ℝ} (a : RootAux.Admissible α γ) (hB : 0 < B) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
      {δ : ℝ}, 0 < δ → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
      {lo hi : State}, hi.toMeasure = lo.toMeasure + ENNReal.ofReal δ • π₀ →
      ∀ {X Y : Paths.Process Ω} {u z : Paths.Field Ω},
      SchemePath d b.scheme γ hi X u → SchemePath d b.scheme γ lo Y z →
      ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, ∀ N : ℕ, 3 ≤ N →
      let k := powerIndex α γ
      let Qt := Bias.law P (ratio X Y δ) t
      ∀ {E : Type w} [MeasurableSpace E] {R : Measure E} {r : Ω → E},
        MeasurePreserving r Qt R →
        ∀ {D : Set E} {f : E → ℝ}, MeasurableSet D → Measurable f →
        (∀ᵐ ω ∂Qt, r ω ∈ D ↔ ω ∈ highBad C (U Y t y k) N) →
        (∀ᵐ ω ∂Qt, f (r ω) = W Y t y k N ω) →
        (∫ e in D, f e ∂R) ≤ K * 2^N * Real.exp (-B*((N:ℝ)/8 - 1)) := by
  obtain ⟨C,K,hC,hK,H⟩ := weighted_actual.{v} a hB
  refine ⟨C,K,hC,hK,?_⟩
  intro Ω m P pr F cp rc d b δ hδ π₀ hπ lo hi init X Y u z x yPath t ht ht' y N hN k Qt
    E mE R r map D f md mf event payoff
  have order : lo.toMeasure ≤ hi.toMeasure := by
    rw [init]
    exact Measure.le_add_right le_rfl
  have eq := weighted_record_eq (d:=d) (b:=b) x yPath order hδ ht'
    map C y N md mf event payoff
  exact eq.trans_le (H (d:=d) (b:=b) (lo:=lo) (hi:=hi)
    hδ π₀ init x yPath t ht ht' y N hN)

/-- For canonical height functions, only the finite grid reads and the
    terminal payoff read are needed. These equalities may be proved under P. -/
theorem weighted_heights {α γ B : ℝ} (a : RootAux.Admissible α γ) (hB : 0 < B) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
      {δ : ℝ}, 0 < δ → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
      {lo hi : State}, hi.toMeasure = lo.toMeasure + ENNReal.ofReal δ • π₀ →
      ∀ {X Y : Paths.Process Ω} {u z : Paths.Field Ω},
      SchemePath d b.scheme γ hi X u → SchemePath d b.scheme γ lo Y z →
      ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, ∀ N : ℕ, 3 ≤ N →
      let k := powerIndex α γ
      let Qt := Bias.law P (ratio X Y δ) t
      ∀ {E : Type w} [MeasurableSpace E] {R : Measure E} {r : Ω → E},
        MeasurePreserving r Qt R →
        ∀ {V : ℕ → E → ℝ} {f : E → ℝ},
        (∀ i, 3 ≤ i → i ≤ N → Measurable (V i)) → Measurable f →
        (∀ i, 3 ≤ i → i ≤ N → ∀ᵐ ω ∂P, V i (r ω) = U Y t y k i ω) →
        (∀ᵐ ω ∂P, f (r ω) = W Y t y k N ω) →
        (∫ e in highBad C V N, f e ∂R) ≤ K * 2^N * Real.exp (-B*((N:ℝ)/8 - 1)) := by
  obtain ⟨C,K,hC,hK,H⟩ := weighted_canonical.{v,w} a hB
  refine ⟨C,K,hC,hK,?_⟩
  intro Ω m P pr F cp rc d b δ hδ π₀ hπ lo hi init X Y u z x yPath t ht ht' y N hN k Qt
    E mE R r map V f mv mf height payoff
  have ac : Qt ≪ P := withDensity_absolutelyContinuous _ _
  exact H (d:=d) (b:=b) (lo:=lo) (hi:=hi) hδ π₀ init x yPath t ht ht' y N hN
    map (highBad_meas C mv) mf ((highBad_read C height).filter_mono ac.ae_le)
    (payoff.filter_mono ac.ae_le)

/-- Specialization when the canonical space carries a measurable lower path.
    Its measures need agree with the original lower path only at the grid
    and at the final time, almost surely for the time-t tilt. -/
theorem weighted_lower {α γ B : ℝ} (a : RootAux.Admissible α γ) (hB : 0 < B) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
      {δ : ℝ}, 0 < δ → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
      {lo hi : State}, hi.toMeasure = lo.toMeasure + ENNReal.ofReal δ • π₀ →
      ∀ {X Y : Paths.Process Ω} {u z : Paths.Field Ω},
      SchemePath d b.scheme γ hi X u → SchemePath d b.scheme γ lo Y z →
      ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, ∀ N : ℕ, 3 ≤ N →
      let k := powerIndex α γ
      let Qt := Bias.law P (ratio X Y δ) t
      ∀ {E : Type w} [MeasurableSpace E] {R : Measure E} {r : Ω → E},
        MeasurePreserving r Qt R →
        ∀ (L : Paths.Process E),
        (∀ i, 3 ≤ i → i ≤ N → Measurable (L (cut t i))) → Measurable (L t) →
        (∀ i, 3 ≤ i → i ≤ N → ∀ᵐ ω ∂Qt, L (cut t i) (r ω) = Y (cut t i) ω) →
        (∀ᵐ ω ∂Qt, L t (r ω) = Y t ω) →
        (∫ e in highBad C (U L t y k) N, W L t y k N e ∂R) ≤
          K * 2^N * Real.exp (-B*((N:ℝ)/8 - 1)) := by
  obtain ⟨C,K,hC,hK,H⟩ := weighted_canonical.{v,w} a hB
  refine ⟨C,K,hC,hK,?_⟩
  intro Ω m P pr F cp rc d b δ hδ π₀ hπ lo hi init X Y u z x yPath t ht ht' y N hN k Qt
    E mE R r map L mL mT reads last
  have mv (i : ℕ) (h : 3 ≤ i) (h' : i ≤ N) : Measurable (U L t y k i) :=
    (level_meas k (lag_pos i) y).comp (mL i h h')
  have mf : Measurable (W L t y k N) := by
    rw [show W L t y k N = _ from funext (W_pay L t y k N)]
    exact (pay_meas k (lag N) y).comp mT
  have heights (i : ℕ) (h : 3 ≤ i) (h' : i ≤ N) :
      ∀ᵐ ω ∂Qt, U L t y k i (r ω) = U Y t y k i ω := by
    filter_upwards [reads i h h'] with ω he
    exact congrArg (Laplace30.heatLevel y (lag i) k) he
  have payoff : ∀ᵐ ω ∂Qt, W L t y k N (r ω) = W Y t y k N ω := by
    filter_upwards [last] with ω he
    rw [W_pay,W_pay,he]
  exact H (d:=d) (b:=b) (lo:=lo) (hi:=hi) hδ π₀ init x yPath t ht ht' y N hN
    map (highBad_meas C mv) mf (highBad_read C heights) payoff

end Unified.AncestorGridTail
end
