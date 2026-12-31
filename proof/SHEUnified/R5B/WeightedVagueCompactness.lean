import Unified.Theory06.VagueLevels
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Weighted vague compactness on the actual locally finite measures.
The metric may be chosen separately on every positive level. -/

noncomputable section
open MeasureTheory Filter Set Topology
open Unified.Theory06.Vague
namespace SHEUnified.R5B

abbrev S (L : ℝ) := {μ : Measure ℝ // IsLocallyFiniteMeasure μ ∧ withinY μ L}

def finite (L : ℝ) (a : Part L) : S L :=
  ⟨a.val, inferInstanceAs (IsLocallyFiniteMeasure (a.val : Measure ℝ)),
    moment_int a.val (by norm_num), a.property⟩

def readTests (L : ℝ) (x : S L) (g : Test) := ∫ z, g z ∂x.val

def point (L : ℝ) (x : S L) : Chart L := by
  letI := x.property.1
  exact ⟨code x.val, truncation x.property.2⟩

theorem point_bijective (L : ℝ) : Function.Bijective (point L) := by
  constructor
  · intro x y h
    let := x.property.1
    let := y.property.1
    exact Subtype.ext (code_inj (μ := x.val) (ν := y.val) (congrArg Subtype.val h))
  · intro x
    obtain ⟨μ,loc,b,e⟩ := state_represents L x
    exact ⟨⟨μ,loc,b⟩, Subtype.ext e⟩

def chartEquiv (L : ℝ) : S L ≃ Chart L :=
  Equiv.ofBijective (point L) (point_bijective L)

theorem point_finite (L : ℝ) (a : Part L) :
    chartEquiv L (finite L a) = embed L a := rfl

theorem chart_convergence (L : ℝ) (s : ℕ → S L) (x : S L) :
    Tendsto (chartEquiv L ∘ s) atTop (𝓝 (chartEquiv L x)) ↔
      realVague (fun n => (s n).val) x.val := by
  let := x.property.1
  rw [tendsto_subtype_rng]
  exact code_vague (seq := fun n => (s n).val) (fun n => (s n).property.1)

/-- The sole constraint on a metric is the convergence test in the manuscript. -/
def IsVague (L : ℝ) [MetricSpace (S L)] : Prop :=
  ∀ (s : ℕ → S L) (x : S L), Tendsto s atTop (𝓝 x) ↔
    realVague (fun n => (s n).val) x.val

abbrev levelMetric (L : ℝ) : MetricSpace (S L) :=
  MetricSpace.induced (chartEquiv L) (chartEquiv L).injective inferInstance

theorem vague_level_metric_equiv (L : ℝ) :
    @IsVague L (levelMetric L) := by
  let := levelMetric L
  have h : IsInducing (chartEquiv L) := ⟨rfl⟩
  intro s x
  exact h.tendsto_nhds_iff.trans (chart_convergence L s x)

/-- Use the metric uniformities, even when a product presentation also
supplies the space with a uniformity. -/
abbrev MetricUC {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) :=
  UniformContinuous f

theorem metric_heine_cantor {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] {f : X → Y} (c : Continuous f) : MetricUC f :=
  CompactSpace.uniformContinuous_of_continuous c

theorem metric_continuous {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (c : MetricUC f) : Continuous f := c.continuous

section Metric
variable {L : ℝ} [MetricSpace (S L)]

theorem vague_uniform_metric_transfer (v : IsVague L) :
    CompactSpace (S L) ∧ DenseRange (finite L) ∧
      MetricUC (chartEquiv L) ∧ MetricUC (chartEquiv L).symm := by
  have c : Continuous (chartEquiv L) := by
    refine continuous_iff_seqContinuous.mpr ?_
    intro s x t
    exact (chart_convergence L s x).mpr ((v s x).mp t)
  have d : Continuous (chartEquiv L).symm := by
    refine continuous_iff_seqContinuous.mpr ?_
    intro s x t
    apply (v _ _).mpr
    apply (chart_convergence L _ _).mp
    simpa only [Function.comp_def, Equiv.apply_symm_apply] using t
  have hc : CompactSpace (S L) := (chartEquiv L).symm.surjective.compactSpace d
  have e : (chartEquiv L).symm ∘ embed L = finite L :=
    funext fun a => (chartEquiv L).symm_apply_eq.mpr (point_finite L a).symm
  refine ⟨hc, ?_, metric_heine_cantor c, metric_heine_cantor d⟩
  rw [← e]
  exact (chartEquiv L).symm.surjective.denseRange.comp (embed_dense L) d

/-- The topology itself, including nonsequential tests for continuity,
is the initial topology for all continuous compactly supported real tests. -/
theorem vague_topology (v : IsVague L) : IsClosedEmbedding (readTests L) := by
  let := (vague_uniform_metric_transfer v).1
  have c : Continuous (readTests L) := by
    refine continuous_iff_seqContinuous.mpr ?_
    intro s x t
    exact tendsto_pi_nhds.mpr ((v s x).mp t)
  apply c.isClosedEmbedding
  intro x y e
  apply (point_bijective L).1
  exact Subtype.ext (funext fun g => congrFun e g.val)

theorem transfer_modulus {F : ℕ → State → ℝ} (v : IsVague L)
    (u : modulus (finite L) (restrict F L)) : modulus (embed L) (restrict F L) := by
  intro ε hp
  obtain ⟨δ, hd, b⟩ := u ε hp
  obtain ⟨η, he, m⟩ := (Metric.uniformContinuous_iff (f := (chartEquiv L).symm)).mp
    (vague_uniform_metric_transfer v).2.2.2 δ hd
  refine ⟨η, he, fun a b' h => b a b' ?_⟩
  have t := m (a := embed L a) (b := embed L b') h
  rwa [← point_finite, ← point_finite, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at t
end Metric

/-- Ambient space, with the topology of all compact test integrals. -/
abbrev LF := {μ : Measure ℝ // IsLocallyFiniteMeasure μ}

def readings (x : LF) (g : Test) := ∫ z, g z ∂x.val

local instance vagueAmbient : TopologicalSpace LF :=
  TopologicalSpace.induced readings inferInstance

def forgetLevel (L : ℝ) (x : S L) : LF := ⟨x.val,x.property.1⟩

theorem compact_vague_closure (L : ℝ) :
    IsCompact (range (forgetLevel L)) ∧
      closure (range (forgetLevel L ∘ finite L)) = range (forgetLevel L) := by
  let := levelMetric L
  have v : IsVague L := vague_level_metric_equiv L
  obtain ⟨hc,hd,_⟩ := vague_uniform_metric_transfer v
  have e : IsEmbedding readings := by
    refine ⟨⟨rfl⟩, ?_⟩
    intro x y he
    let := x.property
    let := y.property
    exact Subtype.ext (code_inj (μ := x.val) (ν := y.val) (funext fun g => congrFun he g.val))
  have := e.t2Space
  have c : Continuous (forgetLevel L) :=
    e.continuous_iff.mpr (vague_topology v).continuous
  have h := isCompact_range c
  refine ⟨h, subset_antisymm (closure_minimal (range_comp_subset_range _ _) h.isClosed) ?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨s,t⟩ := approx_dense hd x
  exact mem_closure_of_tendsto ((c.tendsto x).comp t)
    (Eventually.of_forall fun n => mem_range_self (s n))

abbrev Metrics := ∀ L : ℝ, 0 < L → MetricSpace (S L)

def VagueMetrics (D : Metrics) : Prop :=
  ∀ L (h : 0 < L), @IsVague L (D L h)

def Equi (D : Metrics) (F : ℕ → State → ℝ) : Prop :=
  ∀ L (h : 0 < L), let _ := D L h; modulus (finite L) (restrict F L)

/-- The abstract selection lemma also indexes nonpositive levels.
Such levels contain at most the zero finite measure. -/
theorem all_moduli {D : Metrics} {F : ℕ → State → ℝ}
    (v : VagueMetrics D) (u : Equi D F) :
    ∀ L, modulus (embed L) (restrict F L) := by
  intro L
  by_cases h : 0 < L
  · let := D L h
    exact transfer_modulus (v L h) (u L h)
  have z (a : Part L) : a.val = 0 := by
    by_contra hn
    exact h ((y_pos hn).trans_le a.property)
  intro ε hp
  exact ⟨1,zero_lt_one,fun a b _ n => by
    rw [show a = b from Subtype.ext ((z a).trans (z b).symm),dist_self]
    exact hp⟩

def enlarge {L R : ℝ} (h : L ≤ R) (x : S L) : S R :=
  ⟨x.val,x.property.1,x.property.2.1,x.property.2.2.trans h⟩

def ExtendsOn (D : Metrics) (f : State → ℝ) (l : ∀ L, S L → ℝ) : Prop :=
  (∀ L (h : 0 < L), let _ := D L h; Continuous (l L)) ∧
  (∀ L : ℝ, ∀ a : Part L, l L (finite L a) = f a) ∧
  ∀ L R (h : L ≤ R) (x : S L), l L x = l R (enlarge h x)

theorem pull_extension {D : Metrics} (v : VagueMetrics D) {f : State → ℝ}
    {g : ∀ L, Chart L → ℝ} (h : ∀ L, Extends embed f L (g L)) :
    ExtendsOn D f (fun L => g L ∘ chartEquiv L) := by
  refine ⟨?_,fun L a => (h L).2 a,fun L R p x =>
    compatible p (h L) (h R) (chartEquiv L x)⟩
  intro L p
  let := D L p
  exact (h L).1.comp (metric_continuous (vague_uniform_metric_transfer (v L p)).2.2.1)

def Simultaneous (D : Metrics) (F : ℕ → State → ℝ) (φ : ℕ → ℕ) (f : State → ℝ) : Prop :=
  ∃ (G : ℕ → ∀ L, S L → ℝ) (l : ∀ L, S L → ℝ),
    (∀ n, ExtendsOn D (F n) (G n)) ∧ ExtendsOn D f l ∧
    ∀ L, TendstoUniformly (fun n => G (φ n) L) (l L) atTop

/-- Extend the entire original sequence. Uniqueness on the dense part
identifies these extensions with those of the chosen subsequence. -/
theorem simultaneous_extensions {D : Metrics} {F : ℕ → State → ℝ}
    {φ : ℕ → ℕ} {f : State → ℝ} (v : VagueMetrics D)
    (u : ∀ L, modulus (embed L) (restrict F L))
    (w : uniformExtensions embed (F ∘ φ) f) : Simultaneous D F φ f := by
  choose G e c using fun L => extend_dense (embed_dense L) (u L)
  choose g l h b t using w
  have H (n : ℕ) (L : ℝ) : Extends embed (F n) L (G L n) :=
    ⟨(c L).continuous n,e L n⟩
  refine ⟨fun n L => G L n ∘ chartEquiv L,fun L => l L ∘ chartEquiv L,
    fun n => pull_extension v (g := fun L => G L n) (H n),pull_extension v b,
    fun L => Metric.tendstoUniformly_iff.mpr fun ε hp => ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp (t L) ε hp] with n hn x
  have eq : g L n (chartEquiv L x) = G L (φ n) (chartEquiv L x) :=
    compatible le_rfl (h L n) (H (φ n) L) (chartEquiv L x)
  simpa only [Function.comp_apply, eq] using hn (chartEquiv L x)

/-- The same strictly increasing map works in the relative norm and
on every real level. No choice of continuous extensions is an input. -/
theorem weighted_vague_on_measures {D : Metrics} {F : ℕ → State → ℝ} {C : ℝ}
    (v : VagueMetrics D) (u : Equi D F) (b : familyBound F C) (a : Tail F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, f 0 = 0 ∧ boundedV f ∧ normV f ≤ C ∧
      OnLevels (F ∘ φ) f ∧ Simultaneous D F φ f ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, outer L ε f) ∧
      (∀ n, boundedV (F (φ n) - f)) ∧
      Tendsto (fun n => normV (F (φ n) - f)) atTop (𝓝 0) := by
  have m := all_moduli v u
  obtain ⟨φ,hφ,f,z,p,q,t,w,o,r⟩ := compact_finite m b a
  exact ⟨φ,hφ,f,z,p,q,t,simultaneous_extensions v m w,o,
    fun n => bounded_sub (b (φ n)).2.1 p,r⟩


/-- The topology condition is equivalent to the sequential criterion on
each metric level. In particular it implies the latter without compactness. -/
theorem vague_iff_inducing {L : ℝ} [MetricSpace (S L)] :
    IsVague L ↔ IsInducing (readTests L) := by
  refine ⟨fun v => (vague_topology v).isEmbedding.isInducing,fun h s x => ?_⟩
  rw [h.tendsto_nhds_iff]
  exact tendsto_pi_nhds

def InducesVague (D : Metrics) : Prop :=
  ∀ L (p : 0 < L), let _ := D L p; IsInducing (readTests L)

/-- A single supremum over all indices and all nonzero states off the box.
Including zero keeps the set nonempty at every level. -/
def offBox (F : ℕ → State → ℝ) (L : ℝ) : Set ℝ :=
  insert 0 {r | ∃ (n : ℕ) (ν : NZ), ¬box L ν ∧ ratio (F n) ν = r}

theorem tail_iff_sup {F : ℕ → State → ℝ} {C : ℝ} (b : familyBound F C) :
    Tail F ↔ Tendsto (fun L => sSup (offBox F L)) atTop (𝓝 0) := by
  have inc (L : ℝ) : (0 : ℝ) ∈ offBox F L := mem_insert _ _
  have bd (L : ℝ) : BddAbove (offBox F L) := by
    refine ⟨C, ?_⟩
    rintro _ (rfl | ⟨n,ν,_,rfl⟩)
    · exact (norm_nonneg (b 0).2.1).trans (b 0).2.2
    · exact (ratio_le (b n).2.1 ν).trans (b n).2.2
  constructor
  · intro a
    refine Metric.tendsto_nhds.mpr fun ε p => ?_
    filter_upwards [a (ε/2) (half_pos p)] with L h
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_csSup (bd L) (inc L))]
    refine lt_of_le_of_lt (csSup_le ⟨0,inc L⟩ ?_) (half_lt_self p)
    rintro _ (rfl | ⟨n,ν,o,rfl⟩)
    · exact (half_pos p).le
    · exact h n ν o
  · intro t ε p
    filter_upwards [t.eventually (gt_mem_nhds p)] with L h n ν o
    exact (le_csSup (bd L) (Or.inr ⟨n,ν,o,rfl⟩)).trans h.le

/-- Manuscript entry with the topology of all continuous compact tests
and the relative supremum on the complement of the box. -/
theorem weighted_vague_compactness {D : Metrics} {F : ℕ → State → ℝ} {C : ℝ}
    (v : InducesVague D) (u : Equi D F) (b : familyBound F C)
    (a : Tendsto (fun L => sSup (offBox F L)) atTop (𝓝 0)) :
    (∀ L, IsCompact (range (forgetLevel L)) ∧
      closure (range (forgetLevel L ∘ finite L)) = range (forgetLevel L)) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, f 0 = 0 ∧ boundedV f ∧ normV f ≤ C ∧
      OnLevels (F ∘ φ) f ∧ Simultaneous D F φ f ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, outer L ε f) ∧
      (∀ n, boundedV (F (φ n) - f)) ∧
      Tendsto (fun n => normV (F (φ n) - f)) atTop (𝓝 0) := by
  refine ⟨compact_vague_closure,weighted_vague_on_measures ?_ u b ((tail_iff_sup b).mpr a)⟩
  intro L p
  let := D L p
  exact vague_iff_inducing.mpr (v L p)

/-- Normalized nonnegative sequences used by the discrete eigenfunction argument.
Neither nonnegativity nor normalization is required in the compactness theorem. -/
theorem normalized_limit {D : Metrics} {F : ℕ → State → ℝ}
    (v : InducesVague D) (u : Equi D F) (b : familyBound F 1) (a : Tail F)
    (unit : ∀ n, normV (F n) = 1) (pos : ∀ n x, 0 ≤ F n x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, f 0 = 0 ∧ boundedV f ∧ normV f = 1 ∧
      (∀ x, 0 ≤ f x) ∧ OnLevels (F ∘ φ) f ∧ Simultaneous D F φ f ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, outer L ε f) ∧
      Tendsto (fun n => normV (F (φ n) - f)) atTop (𝓝 0) := by
  obtain ⟨_,φ,m,f,z,p,_,t,w,o,_,r⟩ :=
    weighted_vague_compactness v u b ((tail_iff_sup b).mp a)
  exact ⟨φ,m,f,z,p,inherit_unit t (a.subseq φ) (fun n => b (φ n)) (fun n => unit (φ n)),
    fun x => ge_of_tendsto (t.point x) (Eventually.of_forall fun n => pos (φ n) x),t,w,o,r⟩

end SHEUnified.R5B
