import Unified.Theory11.Strong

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

variable {L : Scheme P α M T} {H : History L N} {b : Ω → State D}

lemma read_agree (hx : Reads H a X) (hy : Reads H b Y) :
    ∀ᵐ ω ∂μ, a ω = b ω → EqOn (X ω) (Y ω) (Iic T) := by
  filter_upwards [hx,hy] with ω h k e u hu
  rw [h u hu,k u hu,observed,observed,e]

/-- A square integrable layer on each initial ball. Agreement on that ball
is simultaneous for all observation times and all stopped paths. -/
structure LocalStrong (H : History L N) (a : Ω → State D) (X : Ω → Path D) : Prop where
  reg : Regular F a X
  pred : Measurable[F.predictable] (fun p : ℝ≥0 × Ω => pre (X p.2) p.1)
  read : Reads H a X
  layers : ∃ V : ℕ → Ω → Path D, (∀ k, Strong H (localStart a k) (V k)) ∧
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ‖a ω‖ ≤ k → EqOn (X ω) (V k ω) (Iic T) ∧
      ∀ σ : Ω → WithTop ℝ≥0, EqOn (haltPath X σ ω) (haltPath (V k) σ ω) (Iic T)

theorem local_strong [F.IsComplete μ] (H : History L N) (ha : Measurable[F 0] a) :
    ∃ X, LocalStrong H a X := by
  choose V hv using fun k => strong_exists H (local_initial (μ := μ) ha k).1
    (local_initial (μ := μ) ha k).2
  have hn (ω) : ∃ k : ℕ, ‖a ω‖ ≤ k := exists_nat_ge _
  let j := fun ω => Nat.find (hn ω)
  have he (ω) : localStart a (j ω) ω = a ω := by
    exact ite_eq_left (Nat.find_spec (hn ω))
  let X : Ω → Path D := fun ω => V (j ω) ω
  have hx : Regular F a X := by
    refine ⟨?_,fun ω => (hv (j ω)).reg.paths ω,fun ω =>
      ((hv (j ω)).reg.starts ω).trans (he ω)⟩
    intro u
    have hi : Measurable[F u] a := ha.mono (F.mono bot_le) le_rfl
    have hm (k) := (hv k).reg.adapted u
    let : MeasurableSpace Ω := F u
    exact Measurable.find (f := fun k ω => V k ω u) (p := fun k ω => ‖a ω‖ ≤ k)
      hm (fun _ => measurableSet_le hi.norm measurable_const) hn
  have hr : Reads H a X := by
    filter_upwards [ae_all_iff.mpr fun k => (hv k).read] with ω hw u hu
    simpa only [observed,he,X] using hw (j ω) u hu
  refine ⟨X,hx,pre_predictable hx.adapted hx.paths,hr,V,hv,?_⟩
  filter_upwards [ae_all_iff.mpr fun k => read_agree hr (hv k).read] with ω hw k hk
  have hh := hw k (by simp [localStart,hk])
  exact ⟨hh,fun σ u hu => hh (mem_Iic.mpr ((cut_le _ _).trans hu))⟩

/-- The deterministic lower sequence still works for the unrestricted initial vector. -/
theorem local_convergence (h : LocalStrong H a X)
    (hv : ∀ n, Driven P N (L.q.d n) M T a (V n)) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun n => V n ω) (X ω) atTop (Iic T) := by
  obtain ⟨Y,hy,he⟩ := h.layers
  choose W hw hc using fun k => (hy k).approx
  filter_upwards [he,ae_all_iff.mpr fun k => (hc k).uniform,
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun n =>
      driven_agree (L.q.pos n) (hv n) (hw k n)] with ω hx hh hd
  obtain ⟨k,hk⟩ := exists_nat_ge ‖a ω‖
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hh k) δ hδ] with n hn u hu
  rw [(hx k hk).1 hu,hd k n (by simp [localStart,hk]) hu]
  exact hn u hu

/-- Any covering family of stopped solutions with these initial truncations
coincides with the constructed path. No second moment of a is used. -/
theorem local_unique (hx : LocalStrong H a X) (σ : ℕ → Ω → WithTop ℝ≥0)
    (W : ℕ → Ω → Path D) (hl : ∀ k, Layer P N 0 M T (σ k) (W k))
    (hi : ∀ k, ∀ᵐ ω ∂μ, localStart a k ω = W k ω 0)
    (hy : ∀ᵐ ω ∂μ, ∃ k : ℕ, ‖a ω‖ ≤ k ∧ (T : WithTop ℝ≥0) ≤ σ k ω ∧
      EqOn (Y ω) (W k ω) (Iic T)) :
    ∀ᵐ ω ∂μ, EqOn (X ω) (Y ω) (Iic T) := by
  obtain ⟨Z,hz,he⟩ := hx.layers
  filter_upwards [hy,he,ae_all_iff.mpr fun k => strong_unique (hz k) (hl k) (hi k)]
    with ω hw hg hu u h
  obtain ⟨k,hk,ht,hh⟩ := hw
  have hd := hu k u h
  rw [haltPath,cut_eq ((WithTop.coe_le_coe.mpr (mem_Iic.mp h)).trans ht)] at hd
  exact ((hg k hk).1 h).trans (hd.trans (hh h).symm)

theorem cap_local [F.IsComplete μ] (N : MarkedPRM α μ F) (P : Model D) (T : ℝ≥0)
    (hM : 0 < M) : ∃ (L : Scheme P α M T) (H : History L N),
      ∀ a : Ω → State D, Measurable[F 0] a → ∃ X, LocalStrong H a X ∧
        ∃ V : ℕ → Ω → Path D, (∀ n, Driven P N (L.q.d n) M T a (V n)) ∧
          ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun n => V n ω) (X ω) atTop (Iic T) := by
  obtain ⟨L⟩ := scheme_exists P α hM T
  obtain ⟨H⟩ := histories L N
  refine ⟨L,H,?_⟩
  intro a ha
  obtain ⟨X,hx⟩ := local_strong H ha
  choose V hv using fun n => driven_exists N P T M (L.q.pos n) ha
  exact ⟨X,hx,V,hv,local_convergence hx hv⟩


/-- The order event can be restricted to the samples where the initial values
are ordered. Truncating the two initial norms separately need not preserve order. -/
theorem local_order [F.IsComplete μ] (hx : LocalStrong H a X) (hy : LocalStrong H b Y) :
    ∀ᵐ ω ∂μ, a ω ≤ b ω → ∀ u ≤ T,
      X ω u ≤ Y ω u ∧ (0 ≤ a ω → 0 ≤ X ω u) := by
  have ha : Measurable[F 0] a := by
    rw [← funext hx.reg.starts]
    exact hx.reg.adapted 0
  have hb : Measurable[F 0] b := by
    rw [← funext hy.reg.starts]
    exact hy.reg.adapted 0
  choose V hv using fun n => driven_exists N P T M (L.q.pos n) ha
  choose W hw using fun n => driven_exists N P T M (L.q.pos n) hb
  filter_upwards [local_convergence hx hv,local_convergence hy hw,
    ae_all_iff.mpr fun n => (hv n).follows,ae_all_iff.mpr fun n => (hw n).follows]
    with ω hc hd hf hg hab u hu
  have he (n) : V n ω u ≤ W n ω u ∧ (0 ≤ a ω → 0 ≤ V n ω u) := by
    obtain ⟨S,l,hs,hr,fx⟩ := hf n
    obtain ⟨R,k,hs',hr',fy⟩ := hg n
    rw [record_unique hs hr hs' hr'] at fx
    simpa [realPath] using cell_cutoff_order (compensation_nonneg α (L.q.pos n)) fx fy
      hab u ⟨u.val_nonneg,hu⟩
  have hh := hc.tendsto_at (mem_Iic.mpr hu)
  exact ⟨le_of_tendsto_of_tendsto hh (hd.tendsto_at (mem_Iic.mpr hu))
    (.of_forall fun n => (he n).1),fun h0 =>
      ge_of_tendsto hh (.of_forall fun n => (he n).2 h0)⟩

theorem local_stopped_order [F.IsComplete μ] (hx : LocalStrong H a X) (hy : LocalStrong H b Y)
    (hab : ∀ᵐ ω ∂μ, a ω ≤ b ω) :
    ∀ᵐ ω ∂μ, ∀ σ : Ω → WithTop ℝ≥0, ∀ u ≤ T,
      haltPath X σ ω u ≤ haltPath Y σ ω u ∧ (0 ≤ a ω → 0 ≤ haltPath X σ ω u) := by
  filter_upwards [local_order hx hy,hab] with ω hw hh σ u hu
  exact hw hh _ ((cut_le (σ ω) u).trans hu)


end Unified.Theory11
