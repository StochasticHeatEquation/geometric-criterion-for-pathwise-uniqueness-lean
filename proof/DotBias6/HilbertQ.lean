import DotBias6.FeeClock
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6


variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {D : MarkedPRM a P F}

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Countable ι]
  {H : ℝ≥0 → Ω → ℝ → E} {N : ℝ≥0 → Ω → E}
  {σ : Ω → ℝ≥0} {S : Set Point}

theorem hilbert_of_scalar
    (hR : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => R p.1.2 p.1.1 p.2))
    (hn : ∀ ω s y, 0 ≤ R ω s y) (ht : ScalarTail D Q R T)
    (b : HilbertBasis ι ℝ E) (hr : r ≤ v) (hv : v ≤ T)
    (hs : ∀ ω, σ ω ≤ v) (h : Tail.Pred F H)
    (hz : ∀ ω t y, σ ω < t → H t ω y = 0)
    (hi : Tail.Jump b D H r v S N)
    (hB : ∀ᵐ ω ∂Q, Tail.clock a.val r v H ω ≤ B)
    (hA : ∀ᵐ ω ∂Q, amplitudeClock a R r (σ ω) ω ≤ A) :
    CompensatedTail Q F a.val (biasTailConstant a) B A r v N := by
  intro l hl G hG
  have hsub : (G ∩ {ω | ∃ t ∈ Icc r v, l < ‖N t ω‖}) ⊆
      G ∩ {ω | ENNReal.ofReal l < Tail.peak (Tail.size N) v ω} := by
    rintro ω ⟨hω,t,ht',hx⟩
    refine ⟨hω,?_⟩
    simp only [mem_ofPred_eq,Tail.peak,Tail.size,lt_iSup_iff,← ofReal_norm]
    exact ⟨t,ht'.2,(ENNReal.ofReal_lt_ofReal_iff (hl.trans hx)).mpr hx⟩
  refine (measure_mono hsub).trans (transfer_prob b
    (c := fun i t ω => ⟪b i,N t ω⟫) (ae_of_all _ fun _ _ _ => rfl) hl ?_)
  intro u
  let f := fun i : u => markedSlice (fun ω s y => component b H i.val s ω y) r v S
  let J := fun (i : u) t ω => ⟪b i.val,N t ω⟫
  have hf (i : u) : Compensated D (f i) (J i) := hi.2.2 i.val
  have hf0 (i : u) (z : Ω × Point) (hp : z.2.1 ≤ r) : f i z = 0 :=
    indicator_of_notMem (fun (hh : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc r v) => hp.not_gt hh.2.1) _
  have hb := sign_tail (predictable_lift hR)
    (fun z => mul_nonneg (hn _ _ _) (le_max_right ..)) ht hr hv hf hf0 hl hG
  have he (s : ℝ≥0) (ω : Ω) : (∑ i : u, (J i s ω)^2) = ∑ i ∈ u, ⟪b i,N s ω⟫^2 :=
    Finset.sum_finset_coe (fun i => ⟪b i,N s ω⟫^2) u
  simp_rw [he] at hb
  refine hb.trans ?_
  rw [← tail_scaling a.property.1,biasTailConstant,mul_assoc,mul_assoc]
  apply mul_le_mul_right
  rw [← mul_assoc, ← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hB,ae_restrict_of_ae hA] with ω hω hω'
  refine le_trans (fee_clock h hR hn ω ((clock_slice a ω _ (hs ω)).trans hω) hω' ?_ ?_ hl)
    (mul_le_mul_left (le_max_right ..) _)
  · intro p hp
    have h0 (i : u) : f i (ω,p) = 0 := by
      by_cases hh : p.1 ≤ r
      · exact hf0 i (ω,p) hh
      have hs' : σ ω < p.1 := lt_of_not_ge fun ht' => hp ⟨lt_of_not_ge hh,ht'⟩
      simp [f,markedSlice,indicator,component,hz ω p.1 p.2.1 hs']
    simp [h0]
  · intro p
    simp only [abs_of_nonneg (Real.sqrt_nonneg _),f,slice_norm]
    by_cases hp : p ∈ S ∩ Prod.fst ⁻¹' Ioc r v
    · rw [markedSlice,indicator_of_mem hp,abs_of_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (le_max_right ..))]
      dsimp only
      apply mul_le_mul_of_nonneg_right _ (le_max_right ..)
      have he' : (∑ i : u, (component b H i.val p.1 ω p.2.1)^2) =
          ‖project b u H p.1 ω p.2.1‖^2 := by
        rw [project_sq]
        exact Finset.sum_finset_coe (fun i => ⟪b i,H p.1 ω p.2.1⟫^2) u
      rw [he',Real.sqrt_sq (norm_nonneg _)]
      exact project_le b u p.1 ω p.2.1
    · rw [markedSlice,indicator_of_notMem hp]
      exact mul_nonneg (norm_nonneg _) (le_max_right ..)

#print axioms hilbert_of_scalar
end DotBias6
