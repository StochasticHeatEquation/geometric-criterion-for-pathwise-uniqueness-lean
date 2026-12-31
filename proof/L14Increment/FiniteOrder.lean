import L14Increment.History

/-! The coupled post-coefficient jumps preserve order at every earlier
atom of the original finite tape. Induction on strict time predecessors
then gives simultaneous order of the two actual stage fields. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

variable (J : Band a k α) (D : MarkedPRM a P F)
  (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1) [F.IsComplete P]

theorem earlier_induction (W : Finset Point) (Q : ℝ≥0 → ℝ → Prop) (T : ℝ≥0)
    (step : ∀ t, 0 < t → t ≤ T →
      (∀ z ∈ W, 0 < z.1 → z.1 < t → Q z.1 z.2.1) → ∀ y, Q t y) :
    ∀ t, 0 < t → t ≤ T → ∀ y, Q t y := by
  classical
  have h (V : Finset Point) (t : ℝ≥0) (ht : 0 < t) (hT : t ≤ T)
      (hv : ∀ z ∈ W, z.1 < t → z ∈ V) : ∀ y, Q t y := by
    induction V using Finset.strongInductionOn generalizing t with
    | _ V ih =>
      apply step t ht hT
      intro z hz hp e
      have sub : V.filter (fun u => u.1 < z.1) ⊂ V :=
        Finset.filter_ssubset.mpr ⟨z,hv z hz e,lt_irrefl _⟩
      exact ih _ sub z.1 hp (e.le.trans hT)
        (fun u hu l => Finset.mem_filter.mpr ⟨hv u hu (l.trans e),l⟩) z.2.1
  exact fun t ht hT => h W t ht hT (fun _ h _ => h)

theorem finite_order (ha : 0 < α) (hm : μ.toMeasure ≤ ν.toMeasure)
    (p : Control F) (T : ℝ≥0)
    (eq : let E := adaptiveDriver D J.pos J.ord k T p.property
          let b := SHEClosed.Conditional.Scheme.power (α:=α)
          let u := stage D J.layer μ b hk hg
          let x := stage E J.layer ν b hk hg
          ∀ᵐ ω ∂P, ∀ t y, p.val t ω y = ratio α γ k u t ω y (x t ω y)) :
    let E := adaptiveDriver D J.pos J.ord k T p.property
    let b := SHEClosed.Conditional.Scheme.power (α:=α)
    let u := stage D J.layer μ b hk hg
    let x := stage E J.layer ν b hk hg
    ∀ᵐ ω ∂P, ∀ t, 0 < t → t ≤ T → ∀ y, u t ω y ≤ x t ω y := by
  classical
  intro E b u x
  let W := activeWindow a J.pos J.hi k T
  let r := recipe J.layer b hk hg
  filter_upwards [eq,D.unit_atoms,D.version W,(Limit.boxes D J.layer).1,
    (Limit.boxes E J.layer).1,sparse_history D J.layer,sparse_history E J.layer]
    with ω he hu hw bd be sd se
  have hwf : D.N ω W.carrier ≠ ∞ := by rw [hw]; exact ENNReal.natCast_ne_top _
  have hf := finitely_many (D.N ω) hwf
  let V := hf.toFinset
  let f := Limit.relabel J.layer
  let h := transform a J.lo J.hi k T p.val ω
  let g := f ∘ h
  have mh : Measurable h := transform_meas _ _ _ _ _ p.property ω
  have mf : Measurable f := Limit.relabel_meas _
  have mg : Measurable g := mf.comp mh
  apply earlier_induction V (fun t y => u t ω y ≤ x t ω y) T
  intro t ht hT ih y
  let N := (D.N ω).restrict (rawPast J t)
  let U := history k (observed D J.layer ω) t
  let X := history k (observed E J.layer ω) t
  have nf : IsFiniteMeasure N := ⟨by
    unfold N
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (rawPast_sub J hT)) (lt_top_iff_ne_top.mpr hwf)⟩
  have eu : U.toMeasure = N.map f :=
    history_map J bd (N:=D.N ω) measurable_id Measure.map_id.symm
      (fun _ => Iff.rfl) (fun _ => ⟨rfl,rfl⟩) t
  have ex : X.toMeasure = N.map g :=
    history_map J be mh rfl (marked_stays J p.val T ω) (fun _ => ⟨rfl,rfl⟩) t
  let R := V.filter (fun z => z ∈ rawPast J t)
  have er : ∀ᵐ z ∂N, z ∈ R := by
    filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem (rawPast_meas J t)] with z hz ht
    exact Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr ⟨rawPast_sub J hT ht,hz⟩,ht⟩
  have eb : ∀ z ∈ R, strength r (Driven.field r μ (1/k) U) (f z) ≤
      strength r (Driven.field r ν (1/k) X) (g z) := by
    intro z hz
    obtain ⟨hv,htz⟩ := Finset.mem_filter.mp hz
    have h1 : f z ∈ sector k t := htz.1
    have h2 : g z ∈ sector k t := htz.1
    have h3 : z.2.2 ∈ Icc J.lo J.hi := J.support ▸ htz.2.2.2
    have l := ih z hv htz.1.1 htz.1.2.1
    have es : (g z).2.2 =
        J.layer.tag (relabel a J.lo J.hi (p.val z.1 ω z.2.1) z.2.2) :=
      congrArg J.layer.tag (ite_eq_left (And.intro (htz.1.2.1.le.trans hT) htz.1.2.2))
    have lu := shot_strength J D μ hk hg bd (sd t) h1
    have lx := shot_strength J E ν hk hg be (se t) h2
    refine lu.le.trans (le_trans ?_ lx.ge)
    rw [es,he]
    exact J.jump ha h3 ENNReal.toReal_nonneg (amp_mono α hg.1 _ l)
  have e := history_order r hm (d:=1/k) (by positivity) (sd t) (se t)
    mf mg eu ex (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨rfl,rfl⟩) R er eb (NNReal.coe_pos.mpr ht) y
  exact NNReal.coe_le_coe.mp ((generated_at D J.layer r μ (d:=1/k) (by positivity)
    bd (sd t) ht le_rfl y).le.trans (e.trans (generated_at E J.layer r ν (d:=1/k)
      (by positivity) be (se t) ht le_rfl y).ge))

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.earlier_induction
#print axioms SHEUnified.L14Increment.finite_order
