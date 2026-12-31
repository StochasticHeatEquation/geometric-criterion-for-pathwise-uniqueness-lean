import Unified.DotTakeover.G04ListR8
open MeasureTheory Set Filter Unified Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Iterate.Data
open Progress Recovery Weights SourceR2

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {j : Index} (D : MarkedPRM j P F) (b : Data)
    {ω : Ω} {t : ℝ≥0} {n : ℕ}

def arrival (D : MarkedPRM j P F) (n : ℕ) := (b.run D (n+1)).r

def postState (D : MarkedPRM j P F) (n : ℕ) :=
  Gate.read D (b.U D n) (post j b.α (b.stageField D n)) 0

def breach (D : MarkedPRM j P F) (n : ℕ) (ω : Ω) :=
  if b.L ≤ mass (b.postState D n ω) then b.arrival D n ω else ⊤

def massTime (D : MarkedPRM j P F) (ω : Ω) :=
  ⨅ n, b.breach D n ω

def cut (D : MarkedPRM j P F) :=
  cap b.T b.α (b.limitField D) b.B

def killed (D : MarkedPRM j P F) : Paths.Field Ω :=
  fun t ω y => if t ∈ Ioc 0 (endTime b.T (b.cut D) ω) then b.limitField D t ω y else 0

def stop (D : MarkedPRM j P F) :=
  first (b.massTime D) b.T b.α (b.killed D) b.B

def jumps (D : MarkedPRM j P F) := hits j b.α (b.killed D) (b.points D)

theorem stage_after (ht : b.arrival D n ω < (t:WithTop ℝ≥0)) (y : ℝ) :
    b.stageField D (n+1) t ω y =
    if mass (b.postState D n ω) < b.L then
       (b.W (b.postState D n ω) ((t:ℝ) - ((b.arrival D n ω).untopD 0:ℝ≥0)) y).toNNReal
    else 0 :=
  ite_eq_left ht

theorem zero_shift (ha : 0 < b.α) (z : ℝ) :
    shift j b.α 0 z = 0 := by
  simp [shift,Real.zero_rpow (div_pos ha (zero_lt_one.trans j.property.1)).ne']

theorem zero_after_breach (hb : b.good) (h : b.L ≤ mass (b.postState D n ω)) :
    b.choice D (n+1) ω = none := by
  cases e : b.choice D (n+1) ω with
  | none => rfl
  | some p =>
    have hh := (b.chosen D e).1.1
    have hz : b.ε ≤ shift j b.α (b.stageField D (n+1) p.1 ω p.2.1) p.2.2 := hh.1.2
    rw [stage_after D b (n:=n) (ω:=ω) (t:=p.1) hh.2,
      ite_eq_right (not_lt.mpr h),zero_shift b hb.1] at hz
    exact (hb.2.1.not_ge hz).elim

theorem mass_zero (hb : b.good) (ht : b.massTime D ω < (t : WithTop ℝ≥0)) (y : ℝ) :
    b.limitField D t ω y = 0 := by
  obtain ⟨n,hn⟩ := iInf_lt_iff.mp ht
  unfold breach at hn
  split_ifs at hn with h
  · rw [limit_eq D b (b.zero_after_breach D hb h),stage_after D b hn,
      ite_eq_right (not_lt.mpr h)]
  exact (not_top_lt hn).elim

omit m in
theorem end_iff {τ : Ω → WithTop ℝ≥0} {v : Paths.Field Ω} :
    t ≤ endTime b.T (first τ b.T b.α v b.B) ω ↔
      t ≤ endTime b.T (cap b.T b.α v b.B) ω ∧ (t:WithTop ℝ≥0) ≤ τ ω := by
  rw [← WithTop.coe_le_coe,coe_end]
  conv_rhs => lhs; rw [← WithTop.coe_le_coe,coe_end]
  simp only [cap,first,le_min_iff,le_top]
  tauto

theorem through : SameTo (b.killed D) (b.limitField D) ω (endTime b.T (b.cut D) ω) :=
  fun s hs ht _ => ite_eq_left (show s ∈ Ioc 0 (endTime b.T (b.cut D) ω) from ⟨hs,ht⟩)

theorem cut_le :
    endTime b.T (b.cut D) ω ≤ endTime b.T (cap b.T b.α (b.killed D) b.B) ω := by
  have h : endTime b.T (b.cut D) ω ≤ endTime b.T (cap b.T b.α (b.limitField D) b.B) ω :=
    le_rfl
  rw [before_iff] at h ⊢
  refine ⟨h.1,fun s hs => ?_⟩
  rw [clock_eq (b.through D) hs.le]
  exact h.2 s hs

theorem killed_after (hb : b.good) (ht : endTime b.T (b.stop D) ω < t) (y : ℝ) :
    b.killed D t ω y = 0 := by
  unfold killed
  split_ifs with h
  · apply b.mass_zero D hb _ y
    exact lt_of_not_ge fun hm => ht.not_ge ((b.end_iff).mpr
      ⟨h.2.trans (b.cut_le D),hm⟩)
  rfl

theorem same_pool (hb : b.good) :
    admitted j b.α (b.killed D) (b.stop D) b.T (Ici b.ε) =
    pool j b.α b.ε b.B b.T (b.limitField D) := by
  ext ⟨ω,p⟩
  constructor
  · intro h
    have hz : b.ε ≤ shift j b.α (b.killed D p.1 ω p.2.1) p.2.2 := h.2
    by_cases ht : p.1 ∈ Ioc 0 (endTime b.T (b.cut D) ω)
    · rw [killed,ite_eq_left ht] at hz
      exact ⟨ht,hz⟩
    rw [killed,ite_eq_right ht,zero_shift b hb.1] at hz
    exact (hb.2.1.not_ge hz).elim
  · intro h
    have hz : b.ε ≤ shift j b.α (b.limitField D p.1 ω p.2.1) p.2.2 := h.2
    have ht : p.1 ∈ Ioc 0 (endTime b.T (b.cut D) ω) := h.1
    have hm : (p.1:WithTop ℝ≥0) ≤ b.massTime D ω := by
      by_contra! hn
      rw [b.mass_zero D hb hn,zero_shift b hb.1] at hz
      exact hb.2.1.not_ge hz
    refine ⟨⟨ht.1,(b.end_iff).mpr ⟨ht.2.trans (b.cut_le D),hm⟩⟩,?_⟩
    change b.ε ≤ shift j b.α (b.killed D p.1 ω p.2.1) p.2.2
    rwa [killed,ite_eq_left ht]

variable [F.IsRightContinuous] [F.IsComplete P]

theorem arrival_stop (hb : b.good) (n : ℕ) : IsStoppingTime F (b.arrival D n) :=
  (b.valid_run D hb (n+1)).1

theorem post_state_meas (hb : b.good) (n : ℕ) :
    Measurable[(b.arrival_stop D hb n).measurableSpace] (b.postState D n) := by
  have hx := b.valid_run D hb n
  have hu := fresh_pred (j:=j) (α:=b.α) (ε:=b.ε) (B:=b.B) (T:=b.T) hx
  have hf := fresh_fin D hb.1 hb.2.1 hx b.B b.T
  exact Gate.read_meas D hu (fun _ h => h.1.1.1) hf (post_pred j b.α hx.2)
    0 b.T (fun _ h => h.1.1.2.trans (min_le_left _ _))

theorem breach_stop (hb : b.good) (n : ℕ) : IsStoppingTime F (b.breach D n) := by
  intro t
  have hm := (b.post_state_meas D hb n)
    (measurableSet_le (measurable_const (a:=b.L)) mass_meas)
  convert hm.2 t using 1
  ext ω
  by_cases h : b.L ≤ mass (b.postState D n ω)
  · simp [breach,h]
  simp [breach,h]; exact (WithTop.coe_lt_top t).not_ge

theorem mass_stop (hb : b.good) : IsStoppingTime F (b.massTime D) :=
  IsStoppingTime.iInf (b.breach_stop D hb)

theorem cut_stop (hb : b.good) : IsStoppingTime F (b.cut D) :=
  first_stop (fun _ => MeasurableSet.const _) (b.limit_pred D hb)

theorem killed_pred (hb : b.good) : Paths.PredictableField F.predictable (b.killed D) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun z : ℝ≥0 × Ω => z.1) := SheTheorem.Picard.predictable_time
  have hs : MeasurableSet {q : ℝ≥0 × Ω | q.1 ∈ Ioc 0 (endTime b.T (b.cut D) q.2)} := by
    have eq : {q : ℝ≥0 × Ω | q.1 ∈ Ioc 0 (endTime b.T (b.cut D) q.2)} =
        {q : ℝ≥0 × Ω | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ b.cut D q.2} ∩
        {q : ℝ≥0 × Ω | q.1 ≤ b.T} := by
      ext q
      exact Core.closed_interval _ _ _ _ (coe_end _ _ _)
    rw [eq]
    exact (SheTheorem.predictable_stochasticInterval (b.cut_stop D hb)).inter
      (measurableSet_le ht measurable_const)
  exact Measurable.ite (measurable_fst hs) (b.limit_pred D hb) measurable_const

theorem stopped (hb : b.good) : IsStoppingTime F (b.stop D) :=
  first_stop (b.mass_stop D hb) (b.killed_pred D hb)

theorem exact_points (hb : b.good) :
    listed D b.α b.ε (b.killed D) (b.stop D) b.T (b.points D) := by
  unfold listed
  rw [same_pool D b hb]
  exact (b.list_spec D hb).mono fun _ h => h.2

theorem marks_ok (hb : b.good) :
    ∀ᵐ ω ∂P, ∀ i ∈ b.jumps D ω, b.ε ≤ i.z ∧ 1 < j.val := by
  filter_upwards [b.exact_points D hb] with ω hx i hi
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
  exact ⟨((hx.2.1 p).mp hp).1.2,j.property.1⟩

theorem rate (hb : b.good) {V : Paths.Process Ω} (had : Adapted F V)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => V t ω)) :
    ∀ (h : Test), Good h → ∀ k : ℝ → ℝ, Measurable k →
    Integrable k ((Branch.stable j).rate b.ε) →
    AEStronglyMeasurable
      (fun ω => useClock (occ b.α (b.killed D) (b.stop D) b.T ω) (eval h V ω)) P ∧
    Integrable (fun ω => pay (eval h V ω) k (b.jumps D ω)) P ∧
    (∫ ω, pay (eval h V ω) k (b.jumps D ω) ∂P) =
      (∫ z, k z ∂(Branch.stable j).rate b.ε) *
      (∫ ω, useClock (occ b.α (b.killed D) (b.stop D) b.T ω) (eval h V ω) ∂P) :=
  raw_rate D hb.2.1 hb.1 (b.killed_pred D hb) (b.mass_stop D hb) had hc (b.exact_points D hb)

end G04.Dual.Iterate.Data
