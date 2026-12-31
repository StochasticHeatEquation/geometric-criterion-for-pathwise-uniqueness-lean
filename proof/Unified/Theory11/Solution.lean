import Unified.Theory11.Halt

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

variable {τ : Ω → WithTop ℝ≥0} {b : Ω → State D} {Y : Ω → Path D}

lemma halt_start (h : Driven P N ε M T a X) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    haltPath X τ ω 0 = a ω := by
  rw [haltPath,cut_eq (show ((0:ℝ≥0) : WithTop ℝ≥0) ≤ τ ω from bot_le),h.starts]

/-- Construct once and then stop at any stopping time, keeping the original filtration. -/
theorem finite_solution [F.IsComplete μ] (N : MarkedPRM α μ F) (P : Model D) (T : ℝ≥0)
    (hε : 0 < ε) (hM : ε < M) (ha : Measurable[F 0] a)
    (ia : Integrable (fun ω => ‖a ω‖^2) μ) :
    ∃ X, Driven P N ε M T a X ∧ Layer P N ε M T (fun _ => ⊤) X ∧
      ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime F τ →
        Adapted F (fun u ω => haltPath X τ ω u) ∧ Layer P N ε M T τ (haltPath X τ) := by
  obtain ⟨X,h⟩ := driven_exists N P T M hε ha
  have hs (τ : Ω → WithTop ℝ≥0) (ht : IsStoppingTime F τ) :=
    And.intro (halt_adapted h.adapted h.paths ht) (driven_layer h ht hε hM ia)
  refine ⟨X,h,?_,hs⟩
  have ht : IsStoppingTime F (fun _ => (⊤ : WithTop ℝ≥0)) := by
    intro u
    simp
  exact (hs _ ht).2

theorem deterministic_solution [F.IsComplete μ] (N : MarkedPRM α μ F) (P : Model D)
    (T : ℝ≥0) (hε : 0 < ε) (hM : ε < M) (b : State D) :
    ∃ X, Driven P N ε M T (fun _ => b) X ∧ Layer P N ε M T (fun _ => ⊤) X := by
  obtain ⟨X,hx,hl,_⟩ := finite_solution (a := fun _ => b) N P T hε hM
    measurable_const (integrable_const _)
  exact ⟨X,hx,hl⟩

theorem finite_pair [F.IsComplete μ] (N : MarkedPRM α μ F) (P : Model D) (T : ℝ≥0)
    (hε : 0 < ε) (hM : ε < M) (ha : Measurable[F 0] a) (hb : Measurable[F 0] b)
    (ia : Integrable (fun ω => ‖a ω‖^2) μ) (ib : Integrable (fun ω => ‖b ω‖^2) μ)
    (hab : ∀ᵐ ω ∂μ, a ω ≤ b ω) :
    ∃ X Y, Driven P N ε M T a X ∧ Driven P N ε M T b Y ∧
      Layer P N ε M T (fun _ => ⊤) X ∧ Layer P N ε M T (fun _ => ⊤) Y ∧
      (∀ᵐ ω ∂μ, ∀ u ≤ T, X ω u ≤ Y ω u ∧ (0 ≤ a ω → 0 ≤ X ω u)) := by
  obtain ⟨X,hx,hl,_⟩ := finite_solution N P T hε hM ha ia
  obtain ⟨Y,hy,hk,_⟩ := finite_solution N P T hε hM hb ib
  refine ⟨X,Y,hx,hy,hl,hk,?_⟩
  have h0 : ∀ᵐ ω ∂μ, X ω 0 ≤ Y ω 0 := hab.mono fun ω hw => by rw [hx.starts,hy.starts]; exact hw
  filter_upwards [finite_order hε hM hl hk h0] with ω h u hu
  simpa only [hx.starts] using h u hu le_top


/-- The finite-band approximants for given cap solutions are now constructed,
even at a common stopping time. No measurable enumeration is an input. -/
theorem cap_order_from_initial [F.IsComplete μ] (hM : 0 < M)
    (hx : Layer P N 0 M T τ X) (hy : Layer P N 0 M T τ Y)
    (mx : Measurable[F 0] (fun ω => X ω 0)) (my : Measurable[F 0] (fun ω => Y ω 0))
    (ix : Integrable (fun ω => ‖X ω 0‖^2) μ) (iy : Integrable (fun ω => ‖Y ω 0‖^2) μ)
    (hab : ∀ᵐ ω ∂μ, X ω 0 ≤ Y ω 0) :
    ∀ᵐ ω ∂μ, ∀ u ≤ T, (u : WithTop ℝ≥0) ≤ τ ω →
      X ω u ≤ Y ω u ∧ (0 ≤ X ω 0 → 0 ≤ X ω u) := by
  let d := fun n : ℕ => M / 2 * (1 / ((n:ℝ) + 1))
  have hp (n) : 0 < d n := by unfold d; positivity
  have hm (n) : d n < M := by
    have h : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (mul_le_of_le_one_right (half_pos hM).le h).trans_lt (half_lt_self hM)
  have ha : Antitone d := by
    intro n k h
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr h) _)) (half_pos hM).le
  have hz : Tendsto d atTop (𝓝 0) := by
    simpa [d] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M/2)
  let U := fun ω => cut (τ ω) T
  have hs : ∀ᵐ ω ∂μ, (U ω : WithTop ℝ≥0) ≤ τ ω :=
    ae_of_all _ fun _ => (le_cut_iff.mp le_rfl).1
  have ho := cap_order hx hy ix iy hab hp hm ha hz U (fun ω => cut_le _ _) hs (by
    intro n
    obtain ⟨V,hV⟩ := driven_exists N P T M (hp n) mx
    obtain ⟨W,hW⟩ := driven_exists N P T M (hp n) my
    exact ⟨_,_,driven_layer hV hx.stop (hp n) (hm n) ix,
      driven_layer hW hx.stop (hp n) (hm n) iy, ae_of_all _ fun ω =>
        ⟨(halt_start hV τ ω).symm,(halt_start hW τ ω).symm⟩⟩)
  filter_upwards [ho] with ω hw u hu ht using hw u (le_cut_iff.mpr ⟨ht,hu⟩)

theorem cap_order_local [F.IsComplete μ] (hM : 0 < M)
    (σ : ℕ → Ω → WithTop ℝ≥0) (V W : ℕ → Ω → Path D)
    (loc : ∀ k, Layer P N 0 M T (σ k) (V k) ∧ Layer P N 0 M T (σ k) (W k) ∧
      Measurable[F 0] (fun ω => V k ω 0) ∧ Measurable[F 0] (fun ω => W k ω 0) ∧
      Integrable (fun ω => ‖V k ω 0‖^2) μ ∧ Integrable (fun ω => ‖W k ω 0‖^2) μ ∧
      (∀ᵐ ω ∂μ, V k ω 0 ≤ W k ω 0))
    (cover : ∀ᵐ ω ∂μ, ∃ k, (T : WithTop ℝ≥0) ≤ σ k ω ∧ EqOn (X ω) (V k ω) (Iic T) ∧
      EqOn (Y ω) (W k ω) (Iic T)) :
    ∀ᵐ ω ∂μ, ∀ u ≤ T, X ω u ≤ Y ω u ∧ (0 ≤ X ω 0 → 0 ≤ X ω u) := by
  have all (k) : ∀ᵐ ω ∂μ, ∀ u ≤ T, (u : WithTop ℝ≥0) ≤ σ k ω →
      V k ω u ≤ W k ω u ∧ (0 ≤ V k ω 0 → 0 ≤ V k ω u) := by
    obtain ⟨hx,hy,mx,my,ix,iy,hab⟩ := loc k
    exact cap_order_from_initial hM hx hy mx my ix iy hab
  filter_upwards [cover,ae_all_iff.mpr all] with ω hw h u hu
  obtain ⟨k,hk,hx,hy⟩ := hw
  rw [hx (mem_Iic.mpr hu),hy (mem_Iic.mpr hu),hx (show (0:ℝ≥0) ∈ Iic T from mem_Iic.mpr bot_le)]
  exact h k u hu ((WithTop.coe_le_coe.mpr hu).trans hk)



/-- All valid readings of one marked measure agree, including the cell
assigned to a boundary point. -/
lemma record_unique {R : Finset Point} {ns : List (Mark D)}
    (hs : Sample P t ε M ν S) (hr : Recorded P ε M t 0 S ms)
    (hs' : Sample P t ε M ν R) (hr' : Recorded P ε M t 0 R ns) : ms = ns := by
  have he : hit ms = hit ns := by
    funext B
    have heq : S = R := Finset.ext fun q => (hs.exact_mem q).trans (hs'.exact_mem q).symm
    subst R
    have hh := (recorded_hit hr B).trans (recorded_hit hr' B).symm
    rw [hit_pos,hit_pos] at hh
    unfold hit
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact (h₂ (hh.mp h₁)).elim
    · exact (h₁ (hh.mpr h₂)).elim
    · rfl
  exact strict_eq (recorded_strict hr).1 (recorded_strict hr').1 (hit_ext he)

theorem prefix_exact (H : Tape P N ε M T) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, ∀ S l, Sample P t ε M (N.N ω) S →
      Recorded P ε M t 0 S l → before t (H.L ω) = l := by
  filter_upwards [H.good] with ω hw t ht S l hs hr
  obtain ⟨R,ha,hb⟩ := hw
  exact record_unique (sample_before ha ht) (recorded_before hb bot_le) hs hr

lemma driven_agree (hε : 0 < ε) (hx : Driven P N ε M T a X) (hy : Driven P N ε M T b Y) :
    ∀ᵐ ω ∂μ, a ω = b ω → EqOn (X ω) (Y ω) (Iic T) := by
  filter_upwards [hx.follows,hy.follows] with ω hw hv he u hu
  obtain ⟨S,l,hs,hr,hf⟩ := hw
  obtain ⟨R,k,hs',hr',hg⟩ := hv
  rw [record_unique hs hr hs' hr',he] at hf
  simpa [realPath] using path_unique (compensation_nonneg α hε) hf hg
    (show (u:ℝ) ∈ Icc (0:ℝ) T from ⟨u.val_nonneg,hu⟩)

def localStart (a : Ω → State D) (n : ℕ) (ω : Ω) :=
  if ‖a ω‖ ≤ n then a ω else 0

lemma local_initial (μ : Measure Ω) [IsProbabilityMeasure μ] (ha : Measurable[F 0] a) (n : ℕ) :
    Measurable[F 0] (localStart a n) ∧
      Integrable (fun ω => ‖localStart a n ω‖^2) μ := by
  have hm : Measurable[F 0] (localStart a n) := by
    let : MeasurableSpace Ω := F 0
    exact Measurable.ite (measurableSet_le ha.norm measurable_const) ha measurable_const
  refine ⟨hm,(integrable_const ((n:ℝ)^2)).mono'
    (((hm.mono (F.le 0) le_rfl).norm.pow_const 2).aestronglyMeasurable) ?_⟩
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold localStart
  split
  · assumption
  · simp

/-- No moment condition on the initial vector. Each bounded initial layer
has the full stopped equation, and the stopped paths eventually agree
simultaneously for all stopping times on the entire deterministic horizon. -/
theorem finite_local [F.IsComplete μ] (N : MarkedPRM α μ F) (P : Model D) (T : ℝ≥0)
    (hε : 0 < ε) (hM : ε < M) (ha : Measurable[F 0] a) :
    ∃ (X : Ω → Path D) (V : ℕ → Ω → Path D), Driven P N ε M T a X ∧
      (∀ n, Driven P N ε M T (localStart a n) (V n) ∧
        Layer P N ε M T (fun _ => ⊤) (V n) ∧
        ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime F σ →
          Layer P N ε M T σ (haltPath (V n) σ)) ∧
      (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, EqOn (X ω) (V n ω) (Iic T) ∧
        ∀ σ : Ω → WithTop ℝ≥0, EqOn (haltPath X σ ω) (haltPath (V n) σ ω) (Iic T)) := by
  obtain ⟨X,hx⟩ := driven_exists N P T M hε ha
  choose V hV hl hs using fun n => finite_solution N P T hε hM
    (local_initial (μ := μ) ha n).1 (local_initial (μ := μ) ha n).2
  refine ⟨X,V,hx,fun n => ⟨hV n,hl n,fun σ hσ => (hs n σ hσ).2⟩,?_⟩
  filter_upwards [ae_all_iff.mpr fun n => driven_agree hε hx (hV n)] with ω hw
  obtain ⟨k,hk⟩ := exists_nat_ge ‖a ω‖
  filter_upwards [eventually_ge_atTop k] with n hn
  have he := hw n (by simp [localStart,hk.trans (Nat.cast_le.mpr hn)])
  exact ⟨he,fun σ u hu => he (mem_Iic.mpr ((cut_le (σ ω) u).trans hu))⟩


end Unified.Theory11
