import Unified.Theory11.AtomicHilbertSelected14
import Unified.Theory11.AtomicHilbertReplacement14

/- Count realizations and identification of the compensated integral on
   the actual pushforward of D.N. The UCP definition after the pushforward
   has no reference to D, the original marks, or the choice of Index. -/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory Unified.Stable Unified.Tail
open SHEClosed.Actual.Limit
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace SHEG14.Selected

variable {a : Index} {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

theorem atomic_rate (a : Index) (hn : 0 < n) :
    select (atomic a hn) (intensity a) = rate n := atomic_intensity a hn

abbrev Windows (n : ℕ) := {A : Set Point // MeasurableSet A ∧ rate n A ≠ ∞}

def window (a : Index) (hn : 0 < n) (B : Windows n) : Window a where
  carrier := origin (atomic a hn) B.val
  measurable := origin_meas _ B.property.1
  finite := by
    rw [← selected_eval _ _ B.property.1,atomic_rate]
    exact B.property.2

def noise (D : MarkedPRM a P F) (hn : 0 < n) (ω : Ω) :=
  select (atomic a hn) (D.N ω)

def count (D : MarkedPRM a P F) (hn : 0 < n) (B : Windows n) :=
  D.count (window a hn B)

@[instance_reducible] def future (c : Windows n → Ω → ℕ) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ A : {B : Windows n // ∀ p ∈ B.val, t < p.1}, MeasurableSpace.comap (c A.val) inferInstance

/-- Same PRM clauses as the ambient MarkedPRM, with its intensity replaced
    by the physical measure dt dy (2 n^2 delta_{1/n}). -/
structure Law (n : ℕ) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (N : Ω → Measure Point) (c : Windows n → Ω → ℕ) : Prop where
  eval : ∀ A, MeasurableSet A → Measurable (fun ω => N ω A)
  meas : ∀ A, Measurable (c A)
  version : ∀ A, ∀ᵐ ω ∂P, N ω A.val = (c A ω : ℝ≥0∞)
  poisson : ∀ A, P.map (c A) = poissonMeasure (rate n A.val).toNNReal
  disjoint : ∀ (k : ℕ) (A : Fin k → Windows n), Pairwise (fun i j => Disjoint (A i).val (A j).val) →
    iIndepFun (fun i => c (A i)) P
  past : ∀ t A, (∀ q ∈ A.val, q.1 ≤ t) → Measurable[F t] (c A)
  independent : ∀ t, Indep (F t) (future c t) P

theorem real_law (D : MarkedPRM a P F) (hn : 0 < n) :
    Law n P F (noise D hn) (count D hn) := by
  constructor
  · intro A hA
    simp only [noise,selected_eval _ _ hA]
    exact D.eval _ (origin_meas _ hA)
  · exact fun _ => D.measurable _
  · intro A
    simp only [noise,selected_eval _ _ A.property.1]
    exact D.version (window a hn A)
  · intro A
    unfold count
    rw [D.law]
    change poissonMeasure (intensity a (origin (atomic a hn) A.val)).toNNReal = _
    rw [← selected_eval _ _ A.property.1,atomic_rate]
  · intro k A h
    exact D.disjoint k (fun i => window a hn (A i)) (fun i j hij => origin_disjoint _ (h hij))
  · intro t A h
    exact D.past t (window a hn A) (fun q hq => h (relabel (atomic a hn) q) hq.1)
  · intro t
    apply indep_of_indep_of_le_right (D.future t)
    unfold future futureCounts
    apply iSup_le
    intro B
    let U : {B : Window a // ∀ p ∈ B.carrier, t < p.1} :=
      ⟨window a hn B.val,fun q hq => B.property (relabel (atomic a hn) q) hq.1⟩
    exact le_iSup (fun V : {B : Window a // ∀ p ∈ B.carrier, t < p.1} =>
      MeasurableSpace.comap (D.count V.val) inferInstance) U

def sweep (a : Index) (hn : 0 < n) (k : ℕ) : Window a where
  carrier := pieces (atomic a hn) (rate n) (intensity a) k
  measurable := pieces_meas _ _ _ _
  finite := pieces_finite _ _ _ (atomic_rate a hn) k

def UCP (n : ℕ) (P : Measure Ω) (N : Ω → Measure Point)
    (f : Ω → Point → ℝ) (I : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ R : ℝ≥0, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun k => P {ω | ∃ t ≤ R,
      ε < |compensatedPiece (rate n) (N ω) (f ω) k t - I t ω|}) atTop (𝓝 0)

def lifted (L : Layer a n) (f : Ω → Point → ℝ) (z : Ω × Point) := pull L (f z.1) z.2

theorem read_piece (D : MarkedPRM a P F) (hn : 0 < n) {f : Ω → Point → ℝ}
    (hf : ∀ ω, Measurable (f ω)) (k : ℕ) (t : ℝ≥0) (ω : Ω) :
    D.value (trunc (sweep a hn) Nat.cast (lifted (atomic a hn) f) k) t ω =
      compensatedPiece (rate n) (noise D hn ω) (f ω) k t := by
  have he : (fun q => trunc (sweep a hn) Nat.cast (lifted (atomic a hn) f) k (ω,q)) =
      pull (atomic a hn) (piece (rate n) k (f ω)) := by
    funext q
    exact piece_pull (atomic a hn) (rate n) (intensity a) k (f ω) q
  rw [MarkedPRM.value,he,noise,finite_read _ _ _ (atomic_rate a hn) _ (hf ω)]
  rfl

theorem ucp_iff (D : MarkedPRM a P F) (hn : 0 < n) {f : Ω → Point → ℝ}
    (hf : ∀ ω, Measurable (f ω)) (I : ℝ≥0 → Ω → ℝ) :
    UCP n P (noise D hn) f I ↔
      D.Converges (trunc (sweep a hn) Nat.cast (lifted (atomic a hn) f)) I := by
  unfold UCP MarkedPRM.Converges
  simp_rw [read_piece D hn hf]

variable [F.IsComplete P] [F.IsRightContinuous] {D : MarkedPRM a P F} {hn : 0 < n}

theorem compensated_read {I : ℝ≥0 → Ω → ℝ} {f : Ω → Point → ℝ}
    (hf : ∀ ω, Measurable (f ω)) (h : Compensated D (lifted (atomic a hn) f) I) :
    UCP n P (noise D hn) f I ∧
      ∀ J, UCP n P (noise D hn) f J → ∀ᵐ ω ∂P, ∀ t, I t ω = J t ω := by
  obtain ⟨conv,unique⟩ := IsIntegral.independent (g:=lifted (atomic a hn) f)
    h.isIntegral h.localCost h.predictable (sweep a hn)
    (pieces_cover (atomic a hn) (rate n) (intensity a)) Nat.cast
    (fun k => Nat.cast_nonneg k) tendsto_natCast_atTop_atTop
  exact ⟨(ucp_iff D hn hf I).mpr conv,fun J hJ => unique J ((ucp_iff D hn hf J).mp hJ)⟩

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {b : HilbertBasis ι ℝ E} {T : ℝ≥0} {H K : ℝ≥0 → Ω → ℝ → E}
    {M J : ℝ≥0 → Ω → E}

def HilbertRead (n : ℕ) (P : Measure Ω) (N : Ω → Measure Point)
    (b : HilbertBasis ι ℝ E) (H : ℝ≥0 → Ω → ℝ → E) (T : ℝ≥0)
    (M : ℝ≥0 → Ω → E) : Prop :=
  ∀ i, UCP n P N (fun ω => marksRead (fun s y => component b H i s ω y) T)
    (fun t ω => inner ℝ (b i) (M t ω))

theorem coordinate (h : Noise.Atomic b D (weight (atomic a hn)) H T M) (p : Pred F H)
    (i : ι) :
    let f := fun ω => marksRead (fun s y => component b H i s ω y) T
    UCP n P (noise D hn) f (fun t ω => inner ℝ (b i) (M t ω)) ∧
      ∀ I, UCP n P (noise D hn) f I → ∀ᵐ ω ∂P, ∀ t, inner ℝ (b i) (M t ω) = I t ω := by
  intro f
  have hm (ω : Ω) : Measurable (f ω) := by
    have hc : Pred F (component b H i) := component_pred b p i
    have ha := Measurable.mono hc (MeasurableSpace.prod_mono
      (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
    have he : Measurable (fun z : ℝ≥0 × ℝ => ((z.1, ω), z.2)) :=
      (measurable_fst.prodMk measurable_const).prodMk measurable_snd
    have hk : Measurable (fun z : ℝ≥0 × ℝ => component b H i z.1 ω z.2) :=
      ha.comp he
    exact marksRead_meas (f := fun s y => component b H i s ω y) hk T
  have he : lifted (atomic a hn) f =
      Noise.field (weight (atomic a hn)) (component b H i) 0 T := by
    funext z
    exact pull_read (atomic a hn) (fun s y => component b H i s z.1 y) T z.2
  apply compensated_read hm
  rw [he]
  exact h.2.2 i

variable [Countable ι]

theorem hilbert_original (h : Noise.Atomic b D (weight (atomic a hn)) H T M)
    (p : Pred F H) :
    HilbertRead n P (noise D hn) b H T M ∧
      ∀ J, HilbertRead n P (noise D hn) b H T J → ∀ᵐ ω ∂P, ∀ t, M t ω = J t ω := by
  refine ⟨fun i => (coordinate h p i).1,?_⟩
  intro J hj
  filter_upwards [ae_all_iff.mpr fun i => (coordinate h p i).2 _ (hj i)] with ω hω t
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hω i t]

end SHEG14.Selected
