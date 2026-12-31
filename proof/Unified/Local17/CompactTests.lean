import Unified.Local17.VagueTests

/-! Relate the metric-closure wording of zoom-smoothing to the test form
used for extraction and access. Only separation and continuity on the
closure are needed, not extensions of the functions being extracted. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

open scoped ContDiff in
abbrev SmoothTest := {g : ℝ → ℝ // ContDiff ℝ ∞ g ∧ HasCompactSupport g}

theorem compact_tests {X : Type*} [MetricSpace X] [CompactSpace X]
    (ev : SmoothTest → X → ℝ) (cont : ∀ g, Continuous (ev g))
    (sep : ∀ x y, (∀ g, ev g x = ev g y) → x = y) {η : ℝ} (hp : 0 < η) :
    ∃ (m : ℕ) (g : Fin m → SmoothTest) (δ : ℝ), 0 < δ ∧
      ∀ x y, (∀ i, |ev (g i) x - ev (g i) y| < δ) → dist x y < η := by
  classical
  let J := SmoothTest × {d : ℝ // 0 < d}
  let U := fun i : J => {p : X × X | i.2.val < |ev i.1 p.1 - ev i.1 p.2|}
  let bad := {p : X × X | η ≤ dist p.1 p.2}
  have cp : IsCompact bad := (isClosed_le continuous_const continuous_dist).isCompact
  have op (i : J) : IsOpen (U i) :=
    isOpen_lt continuous_const (((cont i.1).comp continuous_fst).sub
      ((cont i.1).comp continuous_snd)).abs
  have cov : bad ⊆ ⋃ i : J, U i := by
    rintro ⟨x,y⟩ h
    change η ≤ dist x y at h
    have ne : x ≠ y := dist_pos.mp (hp.trans_le h)
    obtain ⟨g,hg⟩ := not_forall.mp (mt (sep x y) ne)
    have a := abs_pos.mpr (sub_ne_zero.mpr hg)
    exact mem_iUnion.mpr ⟨(g,⟨_,half_pos a⟩),half_lt_self a⟩
  obtain ⟨t,ht⟩ := cp.elim_finite_subcover U op cov
  let e := (Fintype.equivFin (↥t)).symm
  have bound : ∀ᶠ δ : ℝ in 𝓝 0, ∀ i : t, δ < i.val.2.val := by
    exact eventually_all.mpr fun i => gt_mem_nhds i.val.2.property
  obtain ⟨δ,dp,d⟩ := (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ ∀ i : t, δ < i.val.2.val from
    (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
      (bound.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_,fun i => (e i).val.1,δ,dp,fun x y h => ?_⟩
  by_contra! le
  obtain ⟨j,hj,a⟩ := mem_iUnion₂.mp (ht (show (x,y) ∈ bad from le))
  let i : t := ⟨j,hj⟩
  have u := h (e.symm i)
  simp only [e.apply_symm_apply] at u
  exact (lt_asymm a (u.trans (d i)))

theorem testSmoothing_of_compact {P : Kernel State State} {θ : ℝ}
    {X : ℝ → Type*} [∀ L, MetricSpace (X L)] [∀ L, CompactSpace (X L)]
    (emb : ∀ L, {μ : State // Y μ ≤ L} → X L)
    (ev : ∀ L, SmoothTest → X L → ℝ) (cont : ∀ L g, Continuous (ev L g))
    (sep : ∀ L x y, (∀ g, ev L g x = ev L g y) → x = y)
    (rep : ∀ L g μ h, ev L g (emb L ⟨μ,h⟩) = test g.val μ)
    (smooth : ∀ (f : ℕ → State → ℝ) (A : ℝ), (∀ n, Measurable (f n)) →
      (∀ n, CombinedBound V (modulus Y cost θ) (f n) A) →
      ∀ L : ℝ, 0 < L → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
        ∀ μ ν, dist (emb L μ) (emb L ν) < η →
          ∀ n, |act P (f n) μ.val - act P (f n) ν.val| ≤ ε) : testSmoothing P θ := by
  intro f A mf bd L hl ε he
  obtain ⟨η,hη,h⟩ := smooth f A mf bd L hl ε he
  obtain ⟨m,g,δ,hδ,close⟩ := compact_tests (ev L) (cont L) (sep L) hη
  refine ⟨m,fun i => (g i).val,δ,hδ,fun i => (g i).property.1,fun i => (g i).property.2,
    fun μ hμ ν hν d => h ⟨μ,hμ⟩ ⟨ν,hν⟩ (close _ _ ?_)⟩
  intro i
  rw [rep,rep]
  exact d i

end Unified.Local17.Physical
