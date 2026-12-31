import Unified.DotTakeover.B31.HistoryRebuild
import Unified.DotTakeover.B31.HistoryFactors
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Select one sequence of Borel grid sums on the original law. Only a
pathwise event is disintegrated. The stochastic estimate on the new space
can have a different modulus and needs no conditional moment bound. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight

def e (n : ℕ) : ℝ := (2⁻¹ : ℝ)^n
def r (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞)^n
theorem epos (n) : 0 < e n := by unfold e; positivity
theorem rpos (n) : 0 < r n :=
  ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) n
theorem e0 : Tendsto e atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
theorem r0 : Tendsto r atTop (𝓝 0) :=
  ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one

variable {Ω B : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace B] {P : Measure Ω}
    {Z : Ω → State} {Y : Ω → ℝ} {L : Ω → B} {a γ : ℝ} {g : Test} {N : ℕ}

def Risk (P : Measure Ω) (a γ : ℝ) (g : Test) (N : ℕ) (Z : Ω → State) (Y : Ω → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ d : ℝ≥0∞, 0 < d ∧
    Accurate P address (.power (α:=a)) γ g read N (Prod.fst ∘ Z) (Prod.snd ∘ Z) Y
      (target (.power (α:=a)) γ g read) ε η d

def gapSet (a γ : ℝ) (g : Test) (N K m : ℕ) (d : ℝ≥0∞) : Set Space :=
  {x | d ≤ gap a N (target (.power (α:=a)) γ g read x)
    (stencil (.power (α:=a)) γ g read N K m x)}

theorem gapSet_meas (h : Admissible a γ) (hg : Good g) (N K m : ℕ) (d : ℝ≥0∞) :
    MeasurableSet (gapSet a γ g N K m d) := by
  apply IsClosed.measurableSet
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  have hc := simple_cont (.power (α:=a)) h.pos h.sub.le h.lower.le h.low h.high hg coords x N K m
  exact (gap_event h.lower.le (target_cont .power h hg coords x N) hc
    (lt_of_not_ge hx)).mono fun _ hy => not_le.mpr hy

def estimate (a γ : ℝ) (g : Test) (N K m : ℕ) : State → ℝ :=
  proxy address (.power (α:=a)) γ g read N K m

theorem estimate_meas (h : Admissible a γ) (hg : Good g) (N K m : ℕ) :
    Measurable (estimate a γ g N K m) :=
  (proxy_cont address .power h hg coords N K m).measurable

structure GridSeq where
  K : ℕ → ℕ
  m : ℕ → ℕ

/-- Both tests in the graph involve only the recorded state and a scalar. -/
def Bad (a γ : ℝ) (g : Test) (N : ℕ) (s : GridSeq) (n : ℕ) : Set (State × ℝ) :=
  {p | p.1.1 ∈ gapSet a γ g N (s.K n) (s.m n) (r n) ∨
    e n < |p.2 - estimate a γ g N (s.K n) (s.m n) p.1|}

theorem bad_meas (h : Admissible a γ) (hg : Good g) (N : ℕ) (s : GridSeq) (n : ℕ) :
    MeasurableSet (Bad a γ g N s n) :=
  let measurable_abs : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
  ((measurable_fst.comp measurable_fst) (gapSet_meas h hg N (s.K n) (s.m n) (r n))).union
    (measurableSet_lt measurable_const
      (measurable_abs.comp (measurable_snd.sub
        ((estimate_meas h hg N (s.K n) (s.m n)).comp measurable_fst))))

def GoodGraph (a γ : ℝ) (g : Test) (N : ℕ) (s : GridSeq) : Set (State × ℝ) :=
  {p | ∀ᶠ n in atTop, p ∉ Bad a γ g N s n}

theorem goodGraph_meas (h : Admissible a γ) (hg : Good g) (N : ℕ) (s : GridSeq) :
    MeasurableSet (GoodGraph a γ g N s) := by
  have he : GoodGraph a γ g N s = ⋃ i : ℕ, ⋂ n, ⋂ (_ : i ≤ n), (Bad a γ g N s n)ᶜ := by
    ext x
    simp [GoodGraph,eventually_atTop]
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => (bad_meas h hg N s n).compl

theorem geometric_ae {S : ℕ → Set Ω} (h : ∀ n, P (S n) ≤ r n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ S n :=
  ae_eventually_notMem (ne_top_of_le_ne_top
    (show ∑' n, r n ≠ ∞ by unfold r; rw [ENNReal.tsum_geometric_two]; simp)
    (ENNReal.tsum_le_tsum h))

variable [IsProbabilityMeasure P]

theorem select_graph (h : Admissible a γ) (hg : Good g) (hz : Measurable Z)
    (hr : Risk P a γ g N Z Y) :
    ∃ s, ∀ᵐ ω ∂P, (Z ω,Y ω) ∈ GoodGraph a γ g N s := by
  have step (n : ℕ) : ∃ K m : ℕ,
      P {ω | (Z ω).1 ∈ gapSet a γ g N K m (r n)} ≤ r n ∧
      P {ω | e n < |Y ω - estimate a γ g N K m (Z ω)|} ≤ r n := by
    obtain ⟨d,hd,ha⟩ := hr _ (epos n) _ (rpos n)
    let δ := min d (r n)
    have hd' : 0 < δ := lt_min hd (rpos n)
    let U := Prod.fst ∘ Z
    obtain ⟨K,m,hm⟩ := net (P.map U) .power h hg coords N hd' hd'
    change (P.map U) (gapSet a γ g N K m δ) < δ at hm
    have hU : Measurable U := hz.fst
    rw [Measure.map_apply hU (gapSet_meas h hg N K m δ)] at hm
    refine ⟨K,m,(measure_mono ?_).trans (hm.le.trans (min_le_right _ _)),
      (ha.mono (min_le_left _ _)) K m hm.le⟩
    exact fun _ hx => (min_le_right d (r n)).trans hx
  choose K m hK hm using step
  refine ⟨⟨K,m⟩,?_⟩
  filter_upwards [geometric_ae hK,geometric_ae hm] with ω h₁ h₂
  exact (h₁.and h₂).mono fun _ hn => not_or.mpr hn

theorem identify_graph (h : Admissible a γ) (hg : Good g) (hz : Measurable Z)
    (hr : Risk P a γ g N Z Y) {s : GridSeq} {U : Ω → ℝ} (hu : Measurable U)
    (hs : ∀ᵐ ω ∂P, (Z ω,U ω) ∈ GoodGraph a γ g N s) : U =ᵐ[P] Y := by
  let A := fun n => {ω | (Z ω,U ω) ∈ Bad a γ g N s n}
  have hm (n) : MeasurableSet (A n) := (hz.prodMk hu) (bad_meas h hg N s n)
  have ht : Tendsto (fun n => P (A n)) atTop (𝓝 0) := by
    rw [← measure_empty (μ:=P)]
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty hm
    filter_upwards [hs] with ω hω
    change ∀ᶠ n in atTop, ω ∉ A n at hω
    exact hω.mono fun n hn => iff_of_false hn (notMem_empty _)
  have hb (ε : ℝ) (he : 0 < ε) : ∀ᵐ ω ∂P, |U ω - Y ω| ≤ ε + ε := by
    let B := {ω | ¬ |U ω - Y ω| ≤ ε + ε}
    rw [ae_iff]
    change P B = 0
    by_contra hB
    let η := P B / 2
    have hη : 0 < η := ENNReal.half_pos hB
    obtain ⟨d,hd,ha⟩ := hr ε he η hη
    obtain ⟨n,h₁,h₂,h₃⟩ := ((e0.eventually (gt_mem_nhds he)).and
      ((r0.eventually (gt_mem_nhds hd)).and (ht.eventually (gt_mem_nhds (lt_min hd hη))))).exists
    change e n < ε at h₁
    change r n < d at h₂
    change P (A n) < min d η at h₃
    have hn : P (A n) < d := lt_of_lt_of_le h₃ (min_le_left _ _)
    have hn' : P (A n) < η := lt_of_lt_of_le h₃ (min_le_right _ _)
    have hc := ha (s.K n) (s.m n) (le_trans (measure_mono
      (fun ω hx => show ω ∈ A n from Or.inl (h₂.le.trans hx))) hn.le)
    let R := estimate a γ g N (s.K n) (s.m n)
    have hp : B ⊆ A n ∪ {ω | ε < |Y ω - R (Z ω)|} := by
      intro ω hω
      by_contra hn''
      obtain ⟨hl,hy⟩ := not_or.mp hn''
      have hu' : |U ω - R (Z ω)| ≤ e n := le_of_not_gt (fun h' => hl (Or.inr h'))
      have hy' : |Y ω - R (Z ω)| ≤ ε := le_of_not_gt hy
      apply hω
      exact (abs_sub_le (U ω) (R (Z ω)) (Y ω)).trans
        (add_le_add (hu'.trans h₁.le) ((abs_sub_comm _ _).le.trans hy'))
    have hadd : P (A n) + P {ω | ε < |Y ω - R (Z ω)|} < P B := by
      apply lt_of_lt_of_eq _ (ENNReal.add_halves (P B))
      exact ENNReal.add_lt_add_of_lt_of_le (measure_ne_top P _) hn' hc
    exact (not_lt_of_ge ((measure_mono hp).trans (measure_union_le ..))) hadd
  filter_upwards [ae_all_iff.mpr (fun n => hb (e n) (epos n))] with ω hw
  have hz' := ge_of_tendsto' (e0.add e0) hw
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hz'))

/-- Scalar equality need only hold on the original space. On the fibre
the conclusion uses its own stochastic integral and its own risk estimate. -/
theorem transfer [Nonempty State] (h : Admissible a γ) (hg : Good g)
    (hL : Measurable L) (hz : Measurable Z) (hr : Risk P a γ g N Z Y)
    {u : B × State → ℝ} (hu : Measurable u)
    (he : ∀ᵐ ω ∂P, u (L ω,Z ω) = Y ω) :
    ∀ᵐ b ∂P.map L, ∃ s, ∀ᵐ z ∂condDistrib Z L P b,
      (z,u (b,z)) ∈ GoodGraph a γ g N s := by
  obtain ⟨s,hs⟩ := select_graph h hg hz hr
  let G := {p : B × State | (p.2,u p) ∈ GoodGraph a γ g N s}
  have hG : MeasurableSet G := (measurable_snd.prodMk hu) (goodGraph_meas h hg N s)
  have h' : ∀ᵐ ω ∂P, (L ω,Z ω) ∈ G := by
    filter_upwards [he,hs] with ω hω hs'
    exact (show (Z ω,u (L ω,Z ω)) ∈ GoodGraph a γ g N s by rw [hω]; exact hs')
  exact (History.graph hL hz hG h').mono fun _ hω => ⟨s,hω⟩

end SHEUnified.Group11.Fibre
