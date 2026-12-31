import Unified.Theory11.AtomicRepresentative14

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open SheTheorem Unified.Stable Unified.Tail Group13.Band SHEClosed.Actual.Tight SHEG14.Selected
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEG14.V8

variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [NormedAddCommGroup E] [CompleteSpace E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} {N : Ω → Measure Point} {H : ℝ≥0 → Ω → ℝ → E}
    {M : ℝ≥0 → Ω → E} {T r : ℝ≥0}

def increment (r : ℝ≥0) (M : ℝ≥0 → Ω → E) (t : ℝ≥0) (x : Ω) :=
  M t x - M (min r t) x

def windowPiece (n : ℕ) (N : Ω → Measure Point) (H : ℝ≥0 → Ω → ℝ → E)
    (T r : ℝ≥0) (k : ℕ) (t : ℝ≥0) (x : Ω) :=
  (∫ z in {z : Point | z.1 ∈ Ioc r t}, body n k H T x z ∂N x) -
    ∫ z in {z : Point | z.1 ∈ Ioc r t}, body n k H T x z ∂rate n

theorem strip_sub {f : Point → E} {ν : Measure Point} (h : Integrable f ν) (r t : ℝ≥0) :
    (∫ z in {z : Point | z.1 ∈ Ioc r t}, f z ∂ν) =
      (∫ z in {z : Point | z.1 ≤ t}, f z ∂ν) -
        ∫ z in {z : Point | z.1 ≤ min r t}, f z ∂ν := by
  have he : {z : Point | z.1 ∈ Ioc r t} =
      {z : Point | z.1 ≤ t} \ {z : Point | z.1 ≤ min r t} := by
    ext z
    change r < z.1 ∧ z.1 ≤ t ↔ z.1 ≤ t ∧ ¬z.1 ≤ min r t
    rw [le_min_iff]
    constructor
    · exact fun hz => ⟨hz.2,fun k => hz.1.not_ge k.1⟩
    · exact fun hz => ⟨lt_of_not_ge fun k => hz.2 ⟨k,hz.1⟩,hz.1⟩
  rw [he]
  have hcut : MeasurableSet {z : Point | z.1 ≤ min r t} :=
    measurableSet_le measurable_fst measurable_const
  have hsub : {z : Point | z.1 ≤ min r t} ⊆ {z : Point | z.1 ≤ t} :=
    fun _ hz => le_trans hz (min_le_right r t)
  exact setIntegral_sdiff hcut h.integrableOn hsub

/-- A common exceptional set for every truncation and every pair of times.
Both the raw random integral and its compensator use the half-open interval. -/
theorem window_piece (hn : 0 < n) (g : Observed (rate n) P F N) (h : Pred F H)
    (T : ℝ≥0) : ∀ᵐ x ∂P, ∀ k r t,
      windowPiece n N H T r k t x = increment r (vectorPiece n N H T k) t x := by
  have hv : ∀ᵐ x ∂P, ∀ k, N x (spanningSets (rate n) k) ≠ ∞ := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [g.version (measurableSet_spanningSets (rate n) k)
      (measure_spanningSets_lt_top _ _).ne] with x hx
    exact ne_of_eq_of_ne hx (ENNReal.natCast_ne_top _)
  filter_upwards [hv] with x hx k r t
  have hf := body_integrable (ν := N x) (k := k) hn h T x (hx k)
  have hg := body_integrable (ν := rate n) (k := k) hn h T x
    (measure_spanningSets_lt_top (rate n) k).ne
  unfold windowPiece increment vectorPiece
  rw [strip_sub hf r t,strip_sub hg r t]
  abel

/-- No clock expectation, conditional law or new version is used to obtain
the integral on every deterministic subwindow. -/
theorem atomic_window (hn : 0 < n) (g : Observed (rate n) P F N) (h : Pred F H)
    (u : VectorLimit P n N H T M) (r U : ℝ≥0) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun k => P {x | ∃ t ≤ U, ENNReal.ofReal l <
      ‖windowPiece n N H T r k t x - increment r M t x‖ₑ}) atTop (𝓝 0) := by
  have hh := half_pos hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (u U _ hh) (fun _ => bot_le) ?_
  intro k
  apply measure_mono_ae
  filter_upwards [window_piece hn g h T] with x hx
  rintro ⟨t,ht,ht'⟩
  by_contra bad
  let Y := fun s => vectorPiece n N H T k s x - M s x
  have hu (s : ℝ≥0) (hs : s ≤ U) : ‖Y s‖ ≤ l/2 := by
    have le : ‖Y s‖ₑ ≤ ENNReal.ofReal (l/2) :=
      le_of_not_gt fun he => bad ⟨s,hs,he⟩
    rwa [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff hh.le] at le
  have eq : windowPiece n N H T r k t x - increment r M t x = Y t - Y (min r t) := by
    rw [hx k r t]
    unfold increment Y
    abel
  apply ht'.not_ge
  rw [eq,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans
    ((add_le_add (hu t ht) (hu _ ((min_le_right _ _).trans ht))).trans_eq (add_halves l)))

variable {ι : Type*} [Countable ι] {b : HilbertBasis ι ℝ E}
    {a : Index} {S : Set Point} {R : Restricted a S P F}
    [F.IsComplete P] [F.IsRightContinuous]

theorem retained_window (j : R.IsJump b H 0 T M) (h : Pred F H)
    (hf : ∀ᵐ x ∂P, clock a.val 0 T H x ≠ ∞) (r : ℝ≥0) :
    ∃ J, R.IsJump b H r T J ∧ ∀ᵐ x ∂P, ∀ t, J t x = increment r M t x := by
  have hw : ∀ᵐ x ∂P, clock a.val r T H x ≠ ∞ := by
    filter_upwards [hf] with x hx
    exact ne_top_of_le_ne_top hx
      (lintegral_mono_set (Ioc_subset_Ioc_left (NNReal.coe_le_coe.mpr (show 0 ≤ r from bot_le))))
  obtain ⟨J,k⟩ := R.jump_exists b h hw
  obtain ⟨_,e⟩ := (sections (P:=P) (Q:=cloudLaw a)
    ((k.lift h hw).unique ((j.lift h hf).after r))).exists
  exact ⟨J,k,e⟩

theorem white_window {W : WhiteNoise P F} {h : Pred F H}
    {hf : ∀ᵐ x ∂P, clock 2 0 T H x ≠ ∞} (j : Walsh W b h hf M) (r : ℝ≥0) :
    ∃ J, Walsh W b h (clock_window_finite hf r) J ∧
      ∀ᵐ x ∂P, ∀ t, J t x = increment r M t x := by
  obtain ⟨J,k⟩ := walsh_exists b W h (clock_window_finite hf r)
  exact ⟨J,k,j.increments k⟩

end SHEG14.V8
