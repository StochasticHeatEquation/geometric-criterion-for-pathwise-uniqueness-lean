import L14Increment.Predictable

/-! Stabilize the choice of the upper PRM by strict time order of the
original atoms. No independence between the ratio and the past is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

abbrev Control (F : Filtration ℝ≥0 m) :=
  {p : ℝ≥0 → Ω → ℝ → ℝ // PredictableField F p}

def limitControl (p : ℕ → Control F) : Control F :=
  ⟨fun t ω y => limsup (fun n => (p n).val t ω y) atTop,by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.limsup (f:=fun n (z : (ℝ≥0 × Ω) × ℝ) => (p n).val z.1.1 z.1.2 z.2)
      (fun n => (p n).property)⟩

lemma past_agree {ω : Ω} {t : ℝ≥0}
    {D E : MarkedPRM a P F} (L : Limit.Layer a k)
    (hD : Boxes k (observed D L ω)) (hE : Boxes k (observed E L ω))
    (N : Measure Point) {f g : Point → Point} (mf : Measurable f) (mg : Measurable g)
    (ef : D.N ω = N.map f) (eg : E.N ω = N.map g)
    (tf : ∀ z, (f z).1 = z.1) (tg : ∀ z, (g z).1 = z.1)
    (agree : ∀ᵐ z ∂N, z.1 < t → f z = g z) :
    history k (observed D L ω) t = history k (observed E L ω) t := by
  apply Subtype.ext
  change (clean k (observed D L ω)).restrict (sector k t) =
    (clean k (observed E L ω)).restrict (sector k t)
  rw [clean_eq hD,clean_eq hE,observed,observed,ef,eg]
  ext C hc
  have h := hc.inter (sector_meas k t)
  have me := (Limit.relabel_meas L h).inter (Limit.markSet_meas L)
  rw [Measure.restrict_apply hc,Measure.restrict_apply hc,Limit.select,Limit.select,
    Measure.map_apply (Limit.relabel_meas L) h,Measure.map_apply (Limit.relabel_meas L) h,
    Measure.restrict_apply (Limit.relabel_meas L h),Measure.restrict_apply (Limit.relabel_meas L h),
    Measure.map_apply mf me,Measure.map_apply mg me]
  apply measure_congr
  filter_upwards [agree] with z hz
  by_cases e : z.1 < t
  · simp only [mem_preimage,hz e]
  have nf : ¬ (f z).1 < t := by rwa [tf]
  have ng : ¬ (g z).1 < t := by rwa [tg]
  exact iff_of_false (fun h => nf h.1.2.2.1) (fun h => ng h.1.2.2.1)

lemma stabilization (p : ℕ → Control F) (step : Control F → Control F)
    (rec : ∀ n, p (n+1) = step (p n))
    (ω : Ω) (V : Finset Point)
    (h : ∀ n t y, (∀ z ∈ V, z.1 < t → (p n).val z.1 ω z.2.1 =
      (limitControl p).val z.1 ω z.2.1) →
      (step (p n)).val t ω y = (step (limitControl p)).val t ω y) :
    ∀ t y, (limitControl p).val t ω y = (step (limitControl p)).val t ω y := by
  classical
  have aux (W : Finset Point) (t : ℝ≥0) (y : ℝ) (hw : ∀ z ∈ V, z.1 < t → z ∈ W) :
      (∀ᶠ n in atTop, (p n).val t ω y = (limitControl p).val t ω y) ∧
      (limitControl p).val t ω y = (step (limitControl p)).val t ω y := by
    induction W using Finset.strongInductionOn generalizing t y with
    | _ W ih =>
      have a : ∀ᶠ n in atTop, ∀ z ∈ V, z.1 < t → (p n).val z.1 ω z.2.1 =
          (limitControl p).val z.1 ω z.2.1 := by
        apply (eventually_all_finset V).mpr
        intro z hz
        by_cases ht : z.1 < t
        · have sub : W.filter (fun u => u.1 < z.1) ⊂ W :=
            Finset.filter_ssubset.mpr ⟨z,hw z hz ht,lt_irrefl _⟩
          have hsub : ∀ u ∈ V, u.1 < z.1 → u ∈ W.filter (fun v => v.1 < z.1) :=
            fun u hu e => Finset.mem_filter.mpr ⟨hw u hu (e.trans ht),e⟩
          exact (ih _ sub z.1 z.2.1 hsub).1.mono fun _ e _ => e
        exact .of_forall fun _ e => (ht e).elim
      have b : ∀ᶠ n in atTop, (p n).val t ω y = (step (limitControl p)).val t ω y := by
        obtain ⟨N,hN⟩ := eventually_atTop.mp a
        filter_upwards [eventually_ge_atTop (N+1)] with n hn
        obtain _|n := n
        · omega
        rw [rec]
        exact h n _ _ (hN n (by omega))
      have eq : (limitControl p).val t ω y = (step (limitControl p)).val t ω y :=
        (tendsto_const_nhds.congr' (b.mono fun _ e => e.symm)).limsup_eq
      exact ⟨b.mono fun _ e => e.trans eq.symm,eq⟩
  exact fun t y => (aux V t y (fun _ h _ => h)).2

variable [F.IsComplete P]

theorem feedback (D : MarkedPRM a P F) (L : Limit.Layer a k) (μ : FiniteMeasure ℝ)
    (b : SHEClosed.Conditional.Scheme α) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
    (hs : 0 < s) (sm : s ≤ M) (T : ℝ≥0)
    (R : ℝ≥0 → Ω → ℝ → ℝ≥0 → ℝ)
    (hr : ∀ u : Paths.Field Ω, Paths.PredictableField F.predictable u →
      PredictableField F (fun t ω y => R t ω y (u t ω y))) :
    ∃ p : Control F,
      let E := adaptiveDriver D hs sm k T p.property
      ∀ᵐ ω ∂P, ∀ t y, p.val t ω y = R t ω y (stage E L μ b hk hg t ω y) := by
  classical
  let E (p : Control F) := adaptiveDriver D hs sm k T p.property
  let step (p : Control F) : Control F :=
    ⟨fun t ω y => R t ω y (stage (E p) L μ b hk hg t ω y),
      hr _ (stage_pred (E p) L μ b hk hg)⟩
  let init : Control F := ⟨fun _ _ _ => 0,measurable_const⟩
  let v : ℕ → Control F := fun n => step^[n] init
  have recur (n : ℕ) : v (n+1) = step (v n) := Function.iterate_succ_apply' step n init
  let p := limitControl v
  let W := activeWindow a hs M k T
  refine ⟨p,?_⟩
  filter_upwards [D.unit_atoms,D.version W,ae_all_iff.mpr (fun n => (Limit.boxes (E (v n)) L).1),
    (Limit.boxes (E p) L).1] with ω hu hw he hp
  have hf := finitely_many (D.N ω) (s:=W.carrier) (by rw [hw]; exact ENNReal.natCast_ne_top _)
  apply stabilization v step recur ω hf.toFinset
  intro n t y h
  have eq : history k (observed (E (v n)) L ω) t = history k (observed (E p) L ω) t := by
    refine past_agree L (he n) hp (D.N ω)
      (transform_meas a s M k T (v n).property ω) (transform_meas a s M k T p.property ω)
      rfl rfl (fun _ => rfl) (fun _ => rfl) ?_
    filter_upwards [hu] with z hz ht
    by_cases e : z ∈ W.carrier
    · have heq := h z (hf.mem_toFinset.mpr ⟨e,hz⟩) ht
      unfold transform
      rw [heq]
    rcases z with ⟨r,x,w⟩
    change ¬ (r ≤ T ∧ x ∈ Icc (-(k:ℝ)) k ∧ w ∈ Icc s M) at e
    simp only [transform,cell]
    split
    · rename_i l
      have nw : w ∉ Icc s M := fun hw => e ⟨l.1,abs_le.mp l.2,hw⟩
      simp [relabel,nw]
    rfl
  change R t ω y (stage (E (v n)) L μ b hk hg t ω y) = R t ω y (stage (E p) L μ b hk hg t ω y)
  rw [stage,stage,generated,generated,eq]

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.past_agree
#print axioms SHEUnified.L14Increment.stabilization
#print axioms SHEUnified.L14Increment.feedback
