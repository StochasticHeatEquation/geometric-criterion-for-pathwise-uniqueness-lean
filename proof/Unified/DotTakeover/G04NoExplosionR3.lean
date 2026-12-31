import Unified.DotTakeover.G04SourceR2
/-! Strictly later proposals preserve earlier closed-endpoint atoms. -/
open MeasureTheory Set Filter Unified Unified.Stable Unified.Local16
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Progress
open Recovery

variable {Ω : Type*} {j : Index} {α ε B : ℝ} {T t : ℝ≥0}
  {u v : Paths.Field Ω} {ω : Ω}

/-- During exploration only the clock cap is needed. The mass threshold
is checked at the actual updated atom, before making another proposal. -/
def cap (T : ℝ≥0) (α : ℝ) (v : Paths.Field Ω) (B : ℝ) :=
  first (fun _ => ⊤) T α v B

def pool (j : Index) (α ε B : ℝ) (T : ℝ≥0) (v : Paths.Field Ω) :=
  admitted j α v (cap T α v B) T (Ici ε)

theorem cap_eq (T : ℝ≥0) (α : ℝ) (v : Paths.Field Ω) (B : ℝ) (ω : Ω) :
    endTime T (cap T α v B) ω = ClockRoot.hit T α v (ENNReal.ofReal B) ω := by
  apply WithTop.coe_injective
  rw [coe_end,cap,first,min_eq_right (le_top (a := clockTime T α v B ω)),clockTime]
  split_ifs with h
  · exact min_eq_right (WithTop.coe_le_coe.mpr (ClockRoot.hit_le _))
  rw [min_eq_left le_top,ClockRoot.hit,
    RootAux.first_top (ClockRoot.accrued_mono α v ω) (lt_of_not_ge h)]

theorem before_iff :
    t ≤ endTime T (cap T α v B) ω ↔
      t ≤ T ∧ ∀ s, s < t → ClockRoot.accrued α v ω s < ENNReal.ofReal B := by
  rw [cap_eq]
  constructor
  · intro h
    exact ⟨h.trans (ClockRoot.hit_le _),fun _ hst => ClockRoot.before (hst.trans_le h)⟩
  rintro ⟨ht,h⟩
  refine le_csInf ⟨T,Or.inl rfl⟩ ?_
  intro s hs
  rcases hs with rfl|hs
  · exact ht
  exact le_of_not_gt fun hst => (h s hst).not_ge hs.2

def SameTo (v u : Paths.Field Ω) (ω : Ω) (t : ℝ≥0) : Prop :=
  ∀ s, 0 < s → s ≤ t → ∀ y, v s ω y = u s ω y

theorem clock_eq (h : SameTo v u ω t) {s : ℝ≥0} (hs : s ≤ t) :
    ClockRoot.accrued α v ω s = ClockRoot.accrued α u ω s := by
  rw [ClockRoot.accrued,ClockRoot.accrued,ClockRoot.strip_eq]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)]
    with p hp
  have hi : 0 < p.1.toNNReal := Real.toNNReal_pos.mpr hp.1.1
  have he : p.1.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.mpr hp.1.2.le
  rw [Clock.power, Clock.power,h _ hi (he.trans hs)]

theorem pool_iff (h : SameTo v u ω t) {p : Point} (ht : p.1 ≤ t) :
    (ω,p) ∈ pool j α ε B T v ↔ (ω,p) ∈ pool j α ε B T u := by
  have e : p.1 ≤ endTime T (cap T α v B) ω ↔ p.1 ≤ endTime T (cap T α u B) ω := by
    rw [before_iff,before_iff]
    apply and_congr_right
    intro _
    exact forall_congr' fun s => forall_congr' fun hst => by
      rw [clock_eq h (hst.le.trans ht)]
  simp only [pool,admitted,mem_ofPred_eq,mem_Ioc,e]
  exact and_congr_right fun ht' => by rw [h _ ht'.1 ht]

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsRightContinuous] (D : MarkedPRM j P F)
  {w : ℕ → Paths.Field Ω}

def number (α ε B : ℝ) (T : ℝ≥0) (w : ℕ → Paths.Field Ω) (n : ℕ) (ω : Ω) :=
  D.N ω (Prod.mk ω ⁻¹' pool j α ε B T (w n))

theorem finite_liminf (ha : 0 < α) (he : 0 < ε)
    (hw : ∀ n, Paths.PredictableField F.predictable (w n)) (B : ℝ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, liminf (fun n => number D α ε B T w n ω) atTop < ∞ := by
  have ht : IsStoppingTime F (fun _ => (⊤ : WithTop ℝ≥0)) :=
    fun _ => MeasurableSet.const _
  have hx (n : ℕ) := finite_count D ha he (hw n) ht T B measurableSet_Ici (Subset.refl _)
  have hm (n : ℕ) : AEMeasurable (number D α ε B T w n) P := (hx n).1
  apply ae_lt_top' (AEMeasurable.liminf hm)
  apply ne_of_lt
  refine (lintegral_liminf_le' hm).trans_lt ?_
  have hf : marks j (Ici ε) < ∞ := by
    have : IsFiniteMeasure ((Branch.stable j).rate ε) := Branch.rate_finite _ he
    have h := measure_lt_top ((Branch.stable j).rate ε) univ
    change (marks j).restrict (Ici ε) univ < ∞ at h
    rwa [Measure.restrict_apply_univ] at h
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hf (show ENNReal.ofReal B < ∞ from ENNReal.ofReal_lt_top))
  rw [liminf_eq_iSup_iInf_of_nat]
  exact iSup_le fun n => iInf_le_of_le n (iInf_le_of_le (le_refl n) (hx n).2.2.1)

omit m [IsProbabilityMeasure P] [F.IsRightContinuous] in
theorem previous {p : ℕ → Point} (hp : StrictMono fun i => (p i).1)
    (hin : ∀ n, (ω,p n) ∈ pool j α ε B T (w n))
    (hk : ∀ n, SameTo (w n) (w (n+1)) ω (p n).1)
    {i n : ℕ} (h : i ≤ n) : (ω,p i) ∈ pool j α ε B T (w n) := by
  induction n, h using Nat.le_induction with
  | base => exact hin _
  | succ n h ih => exact (pool_iff (hk n) (hp.monotone h)).mp ih

omit [F.IsRightContinuous] in
theorem lower (p : ℕ → Point) (hp : StrictMono fun i => (p i).1)
    (hin : ∀ n, (ω,p n) ∈ pool j α ε B T (w n))
    (hk : ∀ n, SameTo (w n) (w (n+1)) ω (p n).1)
    (hu : ∀ n, 1 ≤ D.N ω {p n}) (n : ℕ) :
    (n : ℝ≥0∞) ≤ number D α ε B T w n ω := by
  have hd : PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun i => ({p i} : Set Point)) := by
    intro i _ k _ hik
    exact Set.disjoint_singleton.mpr (fun e => hik (hp.injective (congrArg Prod.fst e)))
  have hs : (⋃ i ∈ Finset.range n, ({p i} : Set Point)) ⊆
      Prod.mk ω ⁻¹' pool j α ε B T (w n) := by
    refine iUnion₂_subset fun i hi => singleton_subset_iff.mpr ?_
    exact previous hp hin hk (Finset.mem_range.mp hi).le
  have hl := measure_mono (μ := D.N ω) hs
  rw [measure_biUnion_finset hd (fun i _ => measurableSet_singleton _)] at hl
  exact le_trans (by simp) ((Finset.sum_le_sum (s := Finset.range n)
    (f := fun _ => (1:ℝ≥0∞)) (fun i _ => hu i)).trans hl)

/-- No summability, path, list, or common null-set hypothesis. Applies
simultaneously to all increasing sequences of actual atoms on each sample. -/
theorem no_infinite (ha : 0 < α) (he : 0 < ε)
    (hw : ∀ n, Paths.PredictableField F.predictable (w n)) (B : ℝ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ¬ ∃ p : ℕ → Point, (StrictMono fun i => (p i).1) ∧
       (∀ n, (ω,p n) ∈ pool j α ε B T (w n)) ∧
       (∀ n, D.N ω {p n} ≠ 0) ∧
       ∀ n, SameTo (w n) (w (n+1)) ω (p n).1 := by
  filter_upwards [finite_liminf D ha he hw B T, D.all_atoms_ge_one] with ω hf hu
  rintro ⟨p,hp,hi,hn,hk⟩
  apply hf.not_ge
  rw [← ENNReal.iSup_natCast,liminf_eq_iSup_iInf_of_nat]
  exact iSup_mono fun n => le_iInf fun k => le_iInf fun hnk =>
    (Nat.cast_le.mpr hnk).trans (lower D p hp hi hk (fun i => hu _ (hn i)) k)

end G04.Dual.Progress
