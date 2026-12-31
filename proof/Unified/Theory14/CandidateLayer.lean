import Unified.Theory14.CandidateJump

open MeasureTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Candidates

open Filter Topology Unified.Theory14.Source Unified.Theory14.Source.Lift

variable {D : Finset ℤ} {L : Model D} (G : Drift L) (R : ℝ)
variable {Ω : Type} {T : ℝ≥0} {N : ℤ → Ω → Measure Raw} {f : Profile}

theorem layer_consistent {S : ℝ} (hr : 0 ≤ R) (hs : R ≤ S) (hf : Nonneg D f)
    (ω : Ω) {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) < stop G R T N f ω) :
    post G S T N f (t,ω) = post G R T N f (t,ω) := by
  simp only [post,stop,records_lower L T N hr hs ω] at ht ⊢
  exact consistent G R hs hf (ordered_book L T (positive N) (cap L S) ω) ht

theorem post_initial (hf : Nonneg D f) (T : ℝ≥0) (N : ℤ → Ω → Measure Raw) (ω : Ω) :
    post G R T N f (0,ω) = f := by
  classical
  have he : through 0 (records L T N R ω) = [] := by
    by_cases h : Good L T (positive N) ω
    · apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      obtain ⟨hp,ht⟩ := List.mem_filter.mp hp
      exact ((h.full_mem R p).mp hp).2.1.1.not_ge (of_decide_eq_true ht)
    · simp [through,records,book,h]
  change state G R f (records L T N R ω) 0 = f
  rw [state,he]
  change value G R 0 (initial f) = f
  simp [value,evolve,initial,G.zero f hf]

/-- Fields for a single stopped layer, leaving the integrated drift equation
to a proof using the ODE. The bound R can be exceeded at the terminal time. -/
structure Layer {D : Finset ℤ} (L : Model D) {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0) (N : ℤ → Ω → Measure Raw)
    (R : ℝ) (f : Profile) (τ : Ω → WithTop ℝ≥0) (x u : ℝ≥0 × Ω → Profile) : Prop where
  stop : IsStoppingTime F τ
  init : ∀ ω, x (0,ω) = f
  adapted : ∀ s, Measurable[F s] (fun ω => x (s,ω))
  before : ∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) < τ ω → Nonneg D (x (s,ω)) ∧ mass L (x (s,ω)) < R
  left : ∀ ω s, Tendsto (fun r => x (r,ω)) (𝓝[<] s) (𝓝 (u (s,ω)))
  changes : ∀ᵐ ω ∂P, Dual.changes L N τ x u ω
  terminal : Measurable (fun ω => mass L (x (T,ω)))
  positive : ∀ ω s, Nonneg D (x (s,ω))
  hit : ∀ ω (s : ℝ≥0), τ ω ≤ (s : WithTop ℝ≥0) ↔ R ≤ mass L (x (s,ω))

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

theorem layer [F.IsComplete P] (H : SitePRM P L T (positive N))
    (ha : ∀ (i : ↥D) t, Measurable[F t] (fun ω => (N i.val ω).restrict (past t)))
    (hc : ∀ x, Nonneg D x → Continuous (fun t => G.move t x)) (hf : Nonneg D f) :
    Layer L P F T N R f (stop G R T N f) (post G R T N f) (pre G R T N f) := by
  have h := history_records H ha R
  have pos (ω : Ω) (t : ℝ≥0) : Nonneg D (post G R T N f (t,ω)) :=
    (holds G R (run_pos G R (a := initial f) hf (through t (records L T N R ω))) t).1
  have hit (ω : Ω) (t : ℝ≥0) : stop G R T N f ω ≤ (t : WithTop ℝ≥0) ↔
      R ≤ mass L (post G R T N f (t,ω)) := first_hit G R hf (h.sorted ω) t
  refine ⟨crossing_stop G R h f,post_initial G R hf T N,adapted G R h f,
    fun ω t ht => ⟨pos ω t,lt_of_not_ge (mt (hit ω t).mpr ht.not_ge)⟩,
    fun ω t => left_limit G R hc hf (records L T N R ω) t,?_,
    (mass_meas L).comp ((adapted G R h f T).mono (F.le T) le_rfl),pos,hit⟩
  filter_upwards [good_ae H] with ω hw
  exact actual_changes G R hf hw

theorem source_layer [P.IsComplete] {Y : Ω → Space D}
    (hy : MeasurePreserving Y P (law D (fullIntensity L T)))
    (hc : ∀ x, Nonneg D x → Continuous (fun t => G.move t x)) (hf : Nonneg D f) :
    Layer L P (usual P (recorded hy.measurable)) T (driver Y) R f
      (stop G R T (driver Y) f) (post G R T (driver Y) f) (pre G R T (driver Y) f) :=
  layer G R (axis_pull hy).toSite (usual_adapted hy) hc hf

end Unified.Theory14.Candidates
