import Unified.Theory11.CapEquation

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

variable {V : ℕ → Ω → Path D} {τ : Ω → WithTop ℝ≥0} {Y : Ω → Path D}

/-- A deterministic choice shared by all starting values and noise spaces. -/
structure Scheme (P : Model D) (α : Index) (M : ℝ) (T : ℝ≥0) where
  q : Cutoffs α M
  arc : ℕ → State D × ℝ → State D
  cont : ∀ n, Continuous (arc n)
  solves : ∀ n b, arc n (b,0) = b ∧
    Segment P (compensation α (q.d n)) 0 T (fun r => arc n (b,r))

theorem scheme_exists (P : Model D) (α : Index) (hM : 0 < M) (T : ℝ≥0) :
    Nonempty (Scheme P α M T) := by
  obtain ⟨q⟩ := cutoffs α hM
  choose A hA hB using fun n => continuous_arc P (compensation α (q.d n)) T T.val_nonneg
  exact ⟨q,A,hA,hB⟩

variable (L : Scheme P α M T)

def evaluate (u : ℝ≥0) (p : State D × (ℕ → List (Mark D))) :=
  limUnder atTop (fun n => readPath P (L.arc n) u (p.2 n) 0 p.1)

lemma evaluate_measurable (u : ℝ≥0) : Measurable (evaluate L u) := by
  let f := fun (n : ℕ) (p : State D × (ℕ → List (Mark D))) =>
    readPath P (L.arc n) u (p.2 n) 0 p.1
  have hm (n) : StronglyMeasurable (f n) := by
    have h := measurable_uncurry_of_continuous_of_measurable
      (u := fun b l => readPath P (L.arc n) u l 0 b) (read_cont P (L.cont n) _ _)
      (read_word P (L.cont n) u)
    exact (h.comp (measurable_fst.prodMk ((measurable_pi_apply n).comp
      measurable_snd))).stronglyMeasurable
  exact (StronglyMeasurable.limUnder (l := atTop) hm).measurable

abbrev History (L : Scheme P α M T) (N : MarkedPRM α μ F) :=
  ∀ n, Tape P N (L.q.d n) M T

theorem histories [F.IsComplete μ] (N : MarkedPRM α μ F) : Nonempty (History L N) :=
  ⟨fun n => Classical.choice (tape_exists N P T M (L.q.pos n))⟩

variable {L} (H : History L N)

def observed (a : Ω → State D) (u : ℝ≥0) (ω : Ω) :=
  (a ω,fun n => before u ((H n).L ω))

lemma observed_measurable (ha : Measurable[F 0] a) (hu : t ≤ T) :
    Measurable[F t] (observed H a t) := by
  have hi : Measurable[F t] a := ha.mono (F.mono bot_le) le_rfl
  have hn (n) := (H n).past t hu
  let : MeasurableSpace Ω := F t
  exact hi.prodMk (Measurable.of_eval hn)

def Reads (H : History L N) (a : Ω → State D) (X : Ω → Path D) :=
  ∀ᵐ ω ∂μ, ∀ u ≤ T, X ω u = evaluate L u (observed H a u ω)

theorem reads_limit (hv : ∀ n, Driven P N (L.q.d n) M T a (V n))
    (h : ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun n => V n ω) (X ω) atTop (Iic T)) :
    Reads H a X := by
  filter_upwards [h,ae_all_iff.mpr fun n => (hv n).follows,
    ae_all_iff.mpr fun n => (H n).good] with ω hw hf hg u hu
  symm
  apply Tendsto.limUnder_eq
  refine (hw.tendsto_at (mem_Iic.mpr hu)).congr' ?_
  filter_upwards with n
  obtain ⟨S,l,hs,hr,he⟩ := hf n
  obtain ⟨R,hs',hr'⟩ := hg n
  rw [record_unique hs hr hs' hr'] at he
  have hrn := readPath_eq (compensation_nonneg α (L.q.pos n)) (L.solves n)
    (recorded_strict hr').2.2 he (by simp) u ⟨u.val_nonneg,hu⟩
  symm
  apply (causal P (L.arc n) u ((H n).L ω) 0 (a ω)).trans
  simpa only [realPath,Real.toNNReal_coe,NNReal.coe_zero] using hrn


/-- A cap solution includes its approximation on the original space and its causal version. -/
structure Strong (H : History L N) (a : Ω → State D) (X : Ω → Path D) : Prop where
  reg : Regular F a X
  pred : Measurable[F.predictable] (fun p : ℝ≥0 × Ω => pre (X p.2) p.1)
  read : Reads H a X
  approx : ∃ V : ℕ → Ω → Path D, (∀ n, Driven P N (L.q.d n) M T a (V n)) ∧ Approx μ T V X
  size : ∃ G, Covers μ X 0 T G
  layer : Layer P N 0 M T (fun _ => ⊤) X
  halt : ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime F τ →
    Adapted F (fun u ω => haltPath X τ ω u) ∧ Layer P N 0 M T τ (haltPath X τ)

theorem strong_exists [F.IsComplete μ] (ha : Measurable[F 0] a)
    (ia : Integrable (fun ω => ‖a ω‖^2) μ) : ∃ X, Strong H a X := by
  choose V hv using fun n => driven_exists N P T M (L.q.pos n) ha
  obtain ⟨X,hx,h⟩ := approximate L.q hv ia
  have ht : IsStoppingTime F (fun _ => (⊤ : WithTop ℝ≥0)) := by intro u; simp
  exact ⟨X,hx,pre_predictable hx.adapted hx.paths,reads_limit H hv h.uniform,
    ⟨V,hv,h⟩,cap_size L.q hv ia h,cap_layer L.q hv ia h hx ht,
    fun _ hτ => ⟨halt_adapted hx.adapted hx.paths hτ,cap_layer L.q hv ia h hx hτ⟩⟩

theorem cap_solution [F.IsComplete μ] (N : MarkedPRM α μ F) (P : Model D) (T : ℝ≥0)
    (hM : 0 < M) : ∃ (L : Scheme P α M T) (H : History L N),
      ∀ a : Ω → State D, Measurable[F 0] a → Integrable (fun ω => ‖a ω‖^2) μ →
        ∃ X, Strong H a X := by
  obtain ⟨L⟩ := scheme_exists P α hM T
  obtain ⟨H⟩ := histories L N
  exact ⟨L,H,fun _ => strong_exists H⟩

variable {H} {b : Ω → State D}

omit [IsProbabilityMeasure μ] in
lemma covered_initial {S : Ω → ℝ} (hx : Regular F a X) (hs : Covers μ X 0 T S) :
    Integrable (fun ω => ‖X ω 0‖^2) μ := by
  apply hs.1.mono' ((((hx.adapted 0).mono (F.le 0) le_rfl).norm.pow_const 2).aestronglyMeasurable)
  filter_upwards [hs.2.2] with ω hw
  simpa only [Pi.zero_apply,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖X ω 0‖ : ℝ))]
    using hw 0 bot_le

theorem strong_order [F.IsComplete μ] (hx : Strong H a X) (hy : Strong H b Y)
    (hab : ∀ᵐ ω ∂μ, a ω ≤ b ω) :
    ∀ᵐ ω ∂μ, ∀ u ≤ T, X ω u ≤ Y ω u ∧ (0 ≤ a ω → 0 ≤ X ω u) := by
  obtain ⟨S,hs⟩ := hx.size
  obtain ⟨R,hr⟩ := hy.size
  have he := cap_order_from_initial ((L.q.pos 0).trans (L.q.lt 0)) hx.layer hy.layer
    (hx.reg.adapted 0) (hy.reg.adapted 0) (covered_initial hx.reg hs) (covered_initial hy.reg hr)
    (hab.mono fun ω hw => by rw [hx.reg.starts,hy.reg.starts]; exact hw)
  filter_upwards [he] with ω hw u hu
  simpa only [hx.reg.starts] using hw u hu le_top

/-- Uniqueness against any solution of the stopped equation on this PRM. -/
theorem strong_unique (hx : Strong H a X) (hy : Layer P N 0 M T τ Y)
    (he : ∀ᵐ ω ∂μ, a ω = Y ω 0) :
    ∀ᵐ ω ∂μ, ∀ u ≤ T, haltPath X τ ω u = Y ω u := by
  obtain ⟨S,hs⟩ := hx.size
  have h0 (ω) : haltPath X τ ω 0 = X ω 0 := by
    rw [haltPath,cut_eq (show ((0:ℝ≥0) : WithTop ℝ≥0) ≤ τ ω from bot_le)]
  apply cap_unique ((L.q.pos 0).trans (L.q.lt 0)) (hx.halt τ hy.stop).2 hy
  · simpa only [h0] using covered_initial hx.reg hs
  · simpa only [h0,hx.reg.starts] using he


end Unified.Theory11
