import Unified.Theory11.AtomicHilbertTransfer14

/- A projection keeps outer probabilities, including UCP events. Its source
   may use the completion of a product. This matters for complete filtrations
   and does not require measurability of a supremum of an arbitrary version. -/
noncomputable section
open MeasureTheory Set Filter Unified.Stable Unified.Tail Unified.Theory11
open SHEClosed.Actual.Limit
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace SHEG14.Selected

variable {Ω U E : Type*} [m : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {P : Measure Ω} {R : Measure U} {ρ : U → Ω}
    {n : ℕ} {N : Ω → Measure Point} {r T : ℝ≥0}

structure Projection (R : Measure U) (P : Measure Ω) (ρ : U → Ω) : Prop where
  measurable : Measurable ρ
  prob : ∀ G : Set Ω, R (ρ ⁻¹' G) = P G

def first (P : Measure Ω) (Q : Measure U) : NullMeasurableSpace (Ω × U) (P.prod Q) → Ω :=
  fun z => z.1

theorem completed_product (P : Measure Ω) (Q : Measure U) [IsProbabilityMeasure Q] :
    Projection (P.prod Q).completion P (first P Q) := by
  constructor
  · intro G hG
    exact (show MeasurableSet (Prod.fst ⁻¹' G : Set (Ω × U)) from
      measurable_fst hG).nullMeasurableSet
  · intro G
    change (P.prod Q) (Prod.fst ⁻¹' G) = P G
    rw [show (Prod.fst ⁻¹' G : Set (Ω × U)) = G ×ˢ univ by ext; simp,
      Measure.prod_prod,measure_univ,mul_one]

theorem completed_prob (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure U) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (P.prod Q).completion := by
  constructor
  exact measure_univ (μ:=P.prod Q)

theorem Projection.ae (d : Projection R P ρ) {B : Ω → Prop} :
    (∀ᵐ z ∂R, B (ρ z)) ↔ ∀ᵐ ω ∂P, B ω := by
  rw [ae_iff,ae_iff,← d.prob {ω | ¬ B ω}]
  rfl

theorem Projection.restrict (d : Projection R P ρ) {G : Set Ω} (hG : MeasurableSet G) :
    (R.restrict (ρ ⁻¹' G)).map ρ = P.restrict G := by
  have h : R.map ρ = P := by
    ext A hA
    rw [Measure.map_apply d.measurable hA,d.prob]
  rw [← Measure.restrict_map d.measurable hG,h]

theorem Projection.lower (d : Projection R P ρ) {G : Set Ω} (hG : MeasurableSet G)
    (X : Ω → ℝ≥0∞) :
    (∫⁻ ω in G, X ω ∂P) ≤ ∫⁻ z in ρ ⁻¹' G, X (ρ z) ∂R := by
  rw [← d.restrict hG]
  exact lintegral_map_le X d.measurable.aemeasurable

theorem Projection.mean (d : Projection R P ρ) {G : Set Ω} (hG : MeasurableSet G)
    {X : Ω → ℝ≥0∞} (hX : Measurable X) :
    (∫⁻ z in ρ ⁻¹' G, X (ρ z) ∂R) = ∫⁻ ω in G, X ω ∂P := by
  rw [← lintegral_map hX d.measurable,d.restrict hG]

theorem UCP.project_iff {f : Ω → Point → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (d : Projection R P ρ) :
    UCP n R (fun z => N (ρ z)) (fun z => f (ρ z)) (fun t z => I t (ρ z)) ↔
    UCP n P N f I := by
  have he (S : ℝ≥0) (ε : ℝ) (k : ℕ) :
      R {z | ∃ t ≤ S, ε < |compensatedPiece (rate n) (N (ρ z)) (f (ρ z)) k t - I t (ρ z)|} =
      P {ω | ∃ t ≤ S, ε < |compensatedPiece (rate n) (N ω) (f ω) k t - I t ω|} :=
    d.prob {ω | ∃ t ≤ S, ε < |compensatedPiece (rate n) (N ω) (f ω) k t - I t ω|}
  unfold UCP
  simp_rw [he]

def up (ρ : U → Ω) (H : ℝ≥0 → Ω → ℝ → E) := fun t (z : U) => H t (ρ z)
def path (ρ : U → Ω) (M : ℝ≥0 → Ω → E) := fun t (z : U) => M t (ρ z)

variable [NormedAddCommGroup E] {H K : ℝ≥0 → Ω → ℝ → E} {M J : ℝ≥0 → Ω → E}

theorem up_finite (d : Projection R P ρ)
    (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) :
    ∀ᵐ z ∂R, clock 2 0 T (up ρ H) z ≠ ∞ :=
  (d.ae (B:=fun ω => clock 2 0 T H ω ≠ ∞)).mpr hf

variable {ι : Type*} [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {b : HilbertBasis ι ℝ E}

theorem read_project_iff (d : Projection R P ρ) :
    HilbertRead n R (fun z => N (ρ z)) b (up ρ H) T (path ρ M) ↔
    HilbertRead n P N b H T M := by
  unfold HilbertRead
  exact forall_congr' fun i => UCP.project_iff
    (f:=fun ω => marksRead (fun s y => component b H i s ω y) T)
    (I:=fun t ω => inner ℝ (b i) (M t ω)) d

variable [Countable ι] [IsProbabilityMeasure P] [IsProbabilityMeasure R] {F : Filtration ℝ≥0 m}
  {F' : Filtration ℝ≥0 mU}
  [F'.IsComplete R] [F'.IsRightContinuous] {a : Index}
  {D : MarkedPRM a R F'} {hn : 0 < n}

theorem up_pred (base : ∀ t, Measurable[F' t, F t] ρ)
    (p : Pred F H) : Pred F' (up ρ H) := by
  have ht : Measurable[F'.predictable, F.predictable]
      (fun z : ℝ≥0 × U => (z.1,ρ z.2)) := by
    rw [measurable_iff_comap_le]
    refine MeasurableSpace.comap_le_iff_le_map.2
      (measurableSpace_le_predictable_of_measurableSet (𝓕:=F) ?_ ?_)
    · intro A hA
      exact measurableSet_predictable_singleton_bot_prod (𝓕:=F') (base ⊥ hA)
    · intro t A hA
      exact measurableSet_predictable_Ioi_prod (𝓕:=F') (i:=t) (base t hA)
  exact Measurable.comp p (ht.prodMap (show Measurable[borel ℝ,borel ℝ] (id : ℝ → ℝ) from measurable_id))

theorem extend_read (d : Projection R P ρ) (couple : (fun z => N (ρ z)) =ᵐ[R] noise D hn)
    (u : HilbertRead n P N b H T M) :
    HilbertRead n R (noise D hn) b (up ρ H) T (path ρ M) :=
  ((read_project_iff d).mpr u).change couple (ae_of_all _ fun _ _ => rfl)

theorem descent (d : Projection R P ρ) (couple : (fun z => N (ρ z)) =ᵐ[R] noise D hn)
    (base : ∀ t, Measurable[F' t, F t] ρ)
    (p : Pred F H)
    (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (u : HilbertRead n P N b H T M) :
    Noise.Estimates P F M H T 2 1 6400 := by
  have p' := up_pred base p
  obtain ⟨A,j,_,hA,ha⟩ := (construct b D hn p' (up_finite d hf)).2
  have e := ha _ (extend_read d couple u)
  have h := estimates_ae e hA
  constructor
  · let X := fun ω => (⨆ s ∈ Icc (0:ℝ) (T:ℝ), ‖M s.toNNReal ω‖ₑ) ^ (1:ℝ)
    have hx := d.lower (G:=univ) MeasurableSet.univ X
    rw [Measure.restrict_univ,preimage_univ,Measure.restrict_univ] at hx
    have hy := d.mean (G:=univ) MeasurableSet.univ ((p.clock 2 0 T).pow_const ((1:ℝ)/2))
    rw [preimage_univ,Measure.restrict_univ,Measure.restrict_univ] at hy
    exact hx.trans (h.1.trans_eq (congrArg (fun z => (6400:ℝ≥0∞) * z) hy))
  · intro r _
    apply Noise.conditional_of_tests (F.le r)
    intro G hG
    have hb := atomic_hilbert_clock_maximum j p' (base r hG)
    have he : maximum r T A =ᵐ[R.restrict (ρ ⁻¹' G)]
        maximum r T (path ρ M) := ae_restrict_of_ae (maximum_ae e r T)
    rw [lintegral_congr_ae he] at hb
    simp only [ENNReal.rpow_one]
    exact (d.lower (F.le r _ hG) (maximum r T M)).trans
      (hb.trans_eq (congrArg (fun z => (6400:ℝ≥0∞) * z)
        (d.mean (F.le r _ hG) ((p.clock 2 r T).pow_const ((1:ℝ)/2)))))

theorem descent_sub (d : Projection R P ρ) (couple : (fun z => N (ρ z)) =ᵐ[R] noise D hn)
    (base : ∀ t, Measurable[F' t, F t] ρ)
    (p : Pred F H) (q : Pred F K)
    (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (kf : ∀ᵐ ω ∂P, clock 2 0 T K ω ≠ ∞)
    (u : HilbertRead n P N b H T M) (v : HilbertRead n P N b K T J) :
    HilbertRead n P N b (H-K) T (M-J) ∧
    ∀ l : ℝ, 0 < l → ∀ d : ℝ≥0∞,
      P {ω | ENNReal.ofReal l < maximum r T (M-J) ω} ≤
        3200 * (d / ENNReal.ofReal (l^2) + P {ω | d < clock 2 r T (H-K) ω}) := by
  have p' := up_pred base p
  have q' := up_pred base q
  have u' := extend_read d couple u
  have v' := extend_read d couple v
  constructor
  · have h := (same_driver p' q' (up_finite d hf) (up_finite d kf) u' v').1
    exact (read_project_iff d).mp (h.change couple.symm (ae_of_all _ fun _ _ => rfl))
  · intro l hl c
    have h := replaced (r:=r) p' q' (up_finite d hf) (up_finite d kf) u' v' hl c
    rw [← d.prob {ω | ENNReal.ofReal l < maximum r T (M-J) ω},
      ← d.prob {ω | c < clock 2 r T (H-K) ω}]
    exact h

end SHEG14.Selected
