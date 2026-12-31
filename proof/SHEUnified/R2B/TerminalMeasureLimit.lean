import Actual.WeakLaw
import SHEClosed.Conditional.SmoothTests
import SHEClosed.Conditional.MeasurablePaths
import SHEClosed.Conditional.Jumps

/-! Terminal random measures, r2354, terminal-measure-limit-proof.

We retain the whole auxiliary variable and all measure coordinates in every
projection. Since the mass is observed too, the finite laws already suffice.
Only the limit law is used in passing to the decreasing intersection. -/

open Filter Set MeasureTheory TopologicalSpace SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported

noncomputable section
namespace SHEUnified.R2B

/-- Exactly the allowed scalar tests on the real line. -/
def Test (f : ℝ →ᵇ ℝ) : Prop :=
  f = 1 ∨ (ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ HasCompactSupport f)

def family : ℕ × ℕ → C_c(ℝ, ℝ) := Classical.choose smooth_dense

theorem dense_family : DenseTests family := (Classical.choose_spec smooth_dense).1

def probe : ℕ → ℝ →ᵇ ℝ
  | 0 => 1
  | n+1 => (family (Nat.unpair n)).toBoundedContinuousFunction

theorem test_probe (i : ℕ) : Test (probe i) := by
  cases i with
  | zero => exact Or.inl rfl
  | succ n =>
    exact Or.inr ⟨(Classical.choose_spec smooth_dense).2 (Nat.unpair n),
      (family (Nat.unpair n)).hasCompactSupport⟩

/-- The countable observations include the exact mass in slot zero. -/
def read (M : FiniteMeasure ℝ) (j : ℕ) : ℝ := ∫ x, probe j x ∂M

theorem read_mass (M : FiniteMeasure ℝ) : read M 0 = M.toMeasure.real univ := by
  simp [read, probe]

theorem read_test (M : FiniteMeasure ℝ) (j : ℕ × ℕ) :
    read M (Nat.pair j.1 j.2 + 1) = ∫ x, family j x ∂M := by
  simp only [read, probe, Nat.unpair_pair, Prod.mk.eta]
  rfl

theorem read_continuous : Continuous read :=
  continuous_pi fun j =>
    FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id (probe j)

/-- The weak topology is induced by the countable observations. -/
theorem read_inducing : Topology.IsInducing read := by
  apply Topology.isInducing_iff_nhds.mpr
  intro M
  refine le_antisymm (tendsto_iff_comap.mp (read_continuous.tendsto M)) ?_
  let l := comap read (𝓝 (read M))
  have h (i) : Tendsto (fun N => read N i) l (𝓝 (read M i)) :=
    ((continuous_apply i).tendsto (read M)).comp (tendsto_comap (f := read))
  have ht : Tendsto id l (𝓝 M) := by
    refine dense_family.tendsto_weak ?_ (fun j => ?_)
    · simpa only [read_mass, id_eq] using h 0
    simpa only [read_test, id_eq] using h (Nat.pair j.1 j.2 + 1)
  exact tendsto_id'.mp ht

theorem weak_borel : BorelSpace (FiniteMeasure ℝ) := by
  have hm : Measurable read := Measurable.of_eval fun j => pairing_measurable (probe j)
  have hopen : OpensMeasurableSpace (FiniteMeasure ℝ) := by
    refine ⟨?_⟩
    apply MeasurableSpace.generateFrom_le
    intro U hU
    obtain ⟨V, hV, rfl⟩ := read_inducing.isOpen_iff.mp hU
    exact hm hV.measurableSet
  refine ⟨le_antisymm ?_ hopen.borel_le⟩
  have h : @Measurable (FiniteMeasure ℝ) (FiniteMeasure ℝ) (borel _) _ id :=
    @measurable_weak_map (FiniteMeasure ℝ) _ (borel _)
      (@OpensMeasurableSpace.mk _ _ (borel _) le_rfl) id continuous_id
  exact fun _ he => h he

theorem weak_countable : SecondCountableTopology (FiniteMeasure ℝ) :=
  read_inducing.secondCountableTopology

attribute [local instance] weak_borel weak_countable

variable {B : Type*} {d : ℕ}

/-- A finite simultaneous observation. Rows index tests and columns index measures. -/
def observe {k : ℕ} (f : Fin k → ℝ →ᵇ ℝ) (x : B × (Fin d → FiniteMeasure ℝ)) :
    B × (Fin k → Fin d → ℝ) :=
  (x.1, fun j i => ∫ y, f j y ∂(x.2 i))

def project (k : ℕ) (x : B × (Fin d → FiniteMeasure ℝ)) : B × (Fin k → Fin d → ℝ) :=
  observe (fun j : Fin k => probe j.val) x

variable [TopologicalSpace B]

def cylinder (s : Set (B × (Fin d → FiniteMeasure ℝ))) (k : ℕ) :=
  project k ⁻¹' closure (project k '' s)

theorem project_continuous (k : ℕ) : Continuous (project (B := B) (d := d) k) := by
  refine continuous_fst.prodMk (continuous_pi fun j => continuous_pi fun i => ?_)
  exact ((continuous_apply j.val).comp read_continuous).comp
    ((continuous_apply i).comp continuous_snd)

theorem cylinder_anti (s : Set (B × (Fin d → FiniteMeasure ℝ))) :
    Antitone (cylinder s) := by
  intro k l h x hx
  let π : B × (Fin l → Fin d → ℝ) → B × (Fin k → Fin d → ℝ) :=
    fun z => (z.1, fun j => z.2 (Fin.castLE h j))
  have hc : Continuous π := continuous_fst.prodMk
    (continuous_pi fun j => (continuous_apply (Fin.castLE h j)).comp continuous_snd)
  have hm : MapsTo π (project l '' s) (project k '' s) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  exact hm.closure hc (show project l x ∈ closure (project l '' s) from hx)

variable [PolishSpace B]

/-- Approximate all readings up to k by a *single* point of s, including its
B-component. No compactness of s or closedness of its projections is needed. -/
theorem recover_closed {s : Set (B × (Fin d → FiniteMeasure ℝ))} (hs : IsClosed s) :
    (⋂ k, cylinder s k) ⊆ s := by
  let := metrizableSpaceMetric B
  intro x hx
  have step (k : ℕ) : ∃ y ∈ s, dist (project k y) (project k x) < 1 / ((k : ℝ) + 1) := by
    have hk : project k x ∈ closure (project k '' s) := mem_iInter.mp hx k
    obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ :=
      Metric.mem_closure_iff.mp hk (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨y, hy, (dist_comm _ _).trans_lt h⟩
  choose y hy hd using step
  have small (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ k in atTop, dist (project k (y k)) (project k x) < ε := by
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds he)] with k hk using (hd k).trans hk
  have hz : Tendsto (fun k => (y k).1) atTop (𝓝 x.1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [small ε he] with k hk
    rw [Prod.dist_eq] at hk
    exact (le_max_left _ _).trans_lt hk
  have ht (i : Fin d) : Tendsto (fun k => (y k).2 i) atTop (𝓝 (x.2 i)) := by
    apply read_inducing.tendsto_nhds_iff.mpr
    refine tendsto_pi_nhds.mpr fun j => Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [small ε he, eventually_gt_atTop j] with k hk hj
    rw [Prod.dist_eq] at hk
    have hu := (dist_le_pi_dist (project k (y k)).2 (project k x).2 ⟨j,hj⟩).trans_lt
      ((le_max_right _ _).trans_lt hk)
    exact (dist_le_pi_dist ((project k (y k)).2 ⟨j,hj⟩) ((project k x).2 ⟨j,hj⟩) i).trans_lt hu
  have hv : Tendsto (fun k => (y k).2) atTop (𝓝 x.2) := tendsto_pi_nhds.mpr ht
  exact hs.mem_of_tendsto (hz.prodMk_nhds hv) (.of_forall hy)

variable [MeasurableSpace B] [BorelSpace B]
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- It is enough to check simultaneous prefixes of our one dense sequence. -/
theorem law_of_projections
    {Y : ∀ n, Ωn n → B × (Fin d → FiniteMeasure ℝ)}
    {W : Ω → B × (Fin d → FiniteMeasure ℝ)}
    (hy : ∀ n, AEMeasurable (Y n) (Pn n)) (hw : AEMeasurable W P)
    (law : ∀ k, TendstoInDistribution (fun n => project k ∘ Y n) atTop
      (project k ∘ W) Pn P) :
    TendstoInDistribution Y atTop W Pn P := by
  let := metrizableSpaceMetric B
  refine ⟨hy, hw, tendsto_of_forall_isClosed_limsup_le' ?_⟩
  intro s hs
  have hc (k) : IsClosed (cylinder s k) :=
    isClosed_closure.preimage (project_continuous k)
  have hi := tendsto_measure_iInter_atTop (μ := P.map W)
    (fun k => (hc k).measurableSet.nullMeasurableSet) (cylinder_anti s) ⟨0, measure_ne_top _ _⟩
  simp only [Measure.coe_toProbabilityMeasure]
  refine le_trans (ge_of_tendsto' hi ?_) (measure_mono (recover_closed hs))
  intro k
  rw [Function.comp_apply, Measure.map_apply_of_aemeasurable hw (hc k).measurableSet]
  refine le_trans (limsup_le_limsup ?_) (SHEClosed.Actual.Limit.closed_limsup
    (law k) (isClosed_closure (s := project k '' s)))
  filter_upwards with n
  rw [Measure.map_apply_of_aemeasurable (hy n) hs.measurableSet]
  exact measure_mono fun ω hω => subset_closure ⟨Y n ω, hω, rfl⟩

variable {Zn : ∀ n, Ωn n → B} {Z : Ω → B}
    {Xn : ∀ n, Ωn n → Fin d → FiniteMeasure ℝ} {X : Ω → Fin d → FiniteMeasure ℝ}

/-- Every finite family is recorded jointly with the whole of Z and all d measures.
The empty family also records Z. -/
def JointTests (Pn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (Pn n)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Zn : ∀ n, Ωn n → B) (Z : Ω → B)
    (Xn : ∀ n, Ωn n → Fin d → FiniteMeasure ℝ) (X : Ω → Fin d → FiniteMeasure ℝ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → ℝ →ᵇ ℝ), (∀ j, Test (f j)) →
    TendstoInDistribution (fun n ω => observe f (Zn n ω, Xn n ω)) atTop
      (fun ω => observe f (Z ω, X ω)) Pn P

/-- Stronger form. The mass observation handles escape of mass at the
deterministic topology step, without any moment hypothesis on the laws. -/
theorem joint_of_tests
    (hXn : ∀ n, AEMeasurable (Xn n) (Pn n)) (hX : AEMeasurable X P)
    (law : JointTests Pn P Zn Z Xn X) :
    TendstoInDistribution (fun n ω => (Zn n ω, Xn n ω)) atTop
      (fun ω => (Z ω, X ω)) Pn P := by
  have h (k : ℕ) := law k (fun j => probe j.val) (fun j => test_probe j.val)
  exact law_of_projections (fun n => ((h 0).forall_aemeasurable n).fst.prodMk (hXn n))
    ((h 0).aemeasurable_limit.fst.prodMk hX) h

/-- Uniform bounds on the masses of the coordinate mean measures. -/
def MeanBounded (Pn : ∀ n, Measure (Ωn n))
    (Xn : ∀ n, Ωn n → Fin d → FiniteMeasure ℝ) : Prop :=
  ∀ i, ∃ C : ℝ≥0, ∀ n, (∫⁻ ω, (Xn n ω i).toMeasure univ ∂(Pn n)) ≤ (C : ℝ≥0∞)

/-- Uniform tightness of those mean measures. No joint independence is assumed. -/
def MeanTight (Pn : ∀ n, Measure (Ωn n))
    (Xn : ∀ n, Ωn n → Fin d → FiniteMeasure ℝ) : Prop :=
  ∀ i, ∀ ε : ℝ≥0, 0 < ε → ∃ K : Set ℝ, IsCompact K ∧
    ∀ n, (∫⁻ ω, (Xn n ω i).toMeasure Kᶜ ∂(Pn n)) ≤ (ε : ℝ≥0∞)

/-- terminal-measure-limit. The mean assumptions and the separate convergence
of Z are retained as in the paper. They are redundant by the stronger result. -/
theorem terminal_measure_limit
    (hXn : ∀ n, AEMeasurable (Xn n) (Pn n)) (hX : AEMeasurable X P)
    (_hZ : TendstoInDistribution Zn atTop Z Pn P)
    (_hb : MeanBounded Pn Xn) (_ht : MeanTight Pn Xn)
    (law : JointTests Pn P Zn Z Xn X) :
    TendstoInDistribution (fun n ω => (Zn n ω, Xn n ω)) atTop
      (fun ω => (Z ω, X ω)) Pn P :=
  joint_of_tests hXn hX law

end SHEUnified.R2B
