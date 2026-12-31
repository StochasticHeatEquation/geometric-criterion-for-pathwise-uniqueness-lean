import CellTransport20
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable TopologicalSpace SHEUnified.G20Cells
open Unified.Theory11
open scoped NNReal ENNReal Topology Classical
namespace SHEUnified.G20Desc
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {α : Unified.Stable.Index} {D : Finset ℤ}

def visible (F : Filtration ℝ≥0 m) (P : Measure Ω) : Filtration ℝ≥0 m where
  seq t := usual F P t ⊓ m
  mono' _ _ h := inf_le_inf_right _ ((usual F P).mono h)
  le' _ := inf_le_right

def visiblePRM (M : MarkedPRM α P F) : MarkedPRM α P (visible F P) := by
  refine pullPRM M measurable_id Measure.map_id (fun t => ?_) (fun t => ?_)
  · exact fun _ h => ⟨original_le F P t _ h,F.le t _ h⟩
  · rw [MeasurableSpace.comap_id,Indep_iff]
    intro A B hA hB
    exact (Indep_iff _ _ _).mp (usual_future M t) A B hA.1 hB

private theorem sequence_above (t : ℝ≥0) :
    ∃ f : ℕ → ℕ, Tendsto (denseSeq ℝ≥0 ∘ f) atTop (𝓝[≥] t) := by
  open Metric in
    have h (n : ℕ) : ∃ k, denseSeq ℝ≥0 k ∈ Ioi t ∩ ball t (radius n) :=
      (denseRange_denseSeq _).exists_mem_open (isOpen_Ioi.inter isOpen_ball)
        (Filter.nonempty_of_mem (f := 𝓝[>] t) (inter_mem_nhdsWithin _ (ball_mem_nhds _ (radius_pos n))))
  choose f hf using h
  refine ⟨f,tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_,
    Eventually.of_forall fun n => (show t < denseSeq ℝ≥0 (f n) from (hf n).1).le⟩⟩
  intro ε hε
  filter_upwards [radius_zero.eventually (gt_mem_nhds hε)] with n hn
  exact (Metric.mem_ball.mp (hf n).2).trans hn

omit [IsProbabilityMeasure P] in
/-- Remove the completion from the *reference* outcome space before
conditioning. The modification is simultaneous in all real times. -/
theorem raw_version {V : Ω → Cells D}
    (hv : CellAdapted (mΩ := ambient P) (usual F P) V)
    (cv : ∀ ω i, IsCadlag (V ω i)) :
    ∃ W, CellAdapted (visible F P) W ∧ (∀ᵐ ω ∂P, W ω = V ω) := by
  have mh (i : ↥D) (n : ℕ) : AEMeasurable (fun ω => V ω i (denseSeq ℝ≥0 n)) P := by
    apply NullMeasurable.aemeasurable
    intro B hb
    exact (usual F P).le _ _ (hv i _ hb)
  let g := fun i n => (mh i n).mk (fun ω => V ω i (denseSeq ℝ≥0 n))
  choose k hk using sequence_above
  let W : Ω → Cells D := fun ω i t => limUnder atTop fun j => g i (k t j) ω
  have hw (i : ↥D) (t : ℝ≥0) : Measurable (fun ω => W ω i t) :=
    (StronglyMeasurable.limUnder (l := atTop) (fun j =>
      (mh i (k t j)).measurable_mk.stronglyMeasurable)).measurable
  have he : ∀ᵐ ω ∂P, W ω = V ω := by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => (mh i n).ae_eq_mk]
      with ω h
    funext i t
    apply Tendsto.limUnder_eq
    refine (((isRightContinuous_iff_continuousWithinAt_Ici.mp (cv ω i).isRightContinuous)
      t).tendsto.comp (hk t)).congr' ?_
    exact Eventually.of_forall fun n => h i (k t n)
  refine ⟨W,?_,he⟩
  intro i t B hb
  have : (usual F P).IsComplete (completedLaw P) := usual_complete F P
  refine ⟨Filtration.IsComplete.measurableSet_of_ae_eq (𝓕 := usual F P) (μ := completedLaw P)
    (i := t) (hv i t hb) ?_,hw i t hb⟩
  filter_upwards [he] with ω h
  simp only [mem_preimage,h]

def selector (L : Model D) : Model D where
  l := L.l
  hl := L.hl
  e := fun _ => 1
  binary := fun _ => Or.inr rfl
  b := fun x => max x 0
  mono := fun _ _ h => max_le_max h le_rfl
  lip := ⟨1,LipschitzWith.id.max_const 0⟩
  nonneg := fun _ => le_max_right _ _
  zero := max_self _

def unitState (L : Model D) (_ : Ω) : VectorPath D := fun _ _ => L.l

omit m in
theorem unit_raw (L : Model D) (i : ↥D) :
    rawSite (selector L) i (unitState (Ω := Ω) L) =
      (fun p : Ω × Point => siteField (zone L i) p.2) := by
  funext p
  have hl : Function.leftLim (unitState L p.1) p.2.1 = fun _ => L.l :=
    ContinuousWithinAt.leftLim_eq (f := unitState L p.1) continuousWithinAt_const
  simp only [rawSite,place,scalar,erase,active,siteField,mem_ofPred_eq,hl]
  change (if 0 < p.2.1 ∧ p.2.2.1 ∈ zone L i ∧ 0 < p.2.2.2 then
    1 * max (L.l) 0 * p.2.2.2 / L.l else 0) = _
  rw [max_eq_left L.hl.le,one_mul,mul_comm L.l,mul_div_cancel_right₀ _ L.hl.ne']

structure Reference (L : Model D) (M : MarkedPRM α P F) (W : Ω → Cells D) : Prop where
  adapted : CellAdapted (visible F P) W
  cadlag : ∀ᵐ ω ∂P, ∀ i, IsCadlag (W ω i)
  integral : ∀ i, Unified.Stable.IsIntegral (visiblePRM M) (fun _ => siteField (zone L i))
    (fun t ω => W ω i t)


theorem whole_reference [F.IsComplete P] (L : Model D) (M : MarkedPRM α P F)
    (h : Calculus (selector L) M) :
    ∃ V : Ω → Cells D, CellAdapted F V ∧ (∀ ω i, IsCadlag (V ω i)) ∧
      ∀ i, Unified.Stable.IsIntegral M (fun _ => siteField (zone L i)) (fun t ω => V ω i t) := by
  have aux (i : ↥D) : ∃ I, Unified.Stable.IsIntegral M
      (fun _ => siteField (zone L i)) I ∧ Adapted F I ∧ ∀ ω, IsCadlag (fun t => I t ω) := by
    obtain ⟨I,hi,ai,ci⟩ := h.whole (unitState L) (fun _ => measurable_const)
      (fun _ => IsCadlag.const) i
    rw [unit_raw] at hi
    exact ⟨I,hi.isIntegral,ai,ci⟩
  choose I hi ai ci using aux
  exact ⟨fun ω i t => I i t ω,fun i t => ai i t,fun ω i => ci i ω,hi⟩

/-- Existence on the uncompleted reference space. Completion is used for
the integral construction and then removed, preserving the entire path. -/
theorem reference_exists (L : Model D) (M : MarkedPRM α P F)
    (h : Calculus (mΞ := ambient P) (selector L) (usualPRM M)) :
    ∃ W, Reference L M W := by
  have : (usual F P).IsComplete (completedLaw P) := usual_complete F P
  obtain ⟨V,ai,ci,hi⟩ := whole_reference (m := ambient P) L (usualPRM M) h
  obtain ⟨W,hw,he⟩ := raw_version (F := F) (P := P) (V := V) ai ci
  refine ⟨W,hw,?_,?_⟩
  · filter_upwards [he] with ω e i
    rw [e]
    exact ci ω i
  intro i T ε hε
  have q := hi i T ε hε
  apply q.congr'
  filter_upwards with n
  apply measure_congr (μ := P)
  filter_upwards [he] with ω e
  simp only [e]
  rfl

theorem reference_unique {L : Model D} {M : MarkedPRM α P F} {V W : Ω → Cells D}
    (h : Reference L M V) (k : Reference L M W) : V =ᵐ[P] W := by
  filter_upwards [ae_all_iff.mpr fun i => (h.integral i).unique (k.integral i)] with ω q
  exact funext fun i => funext (q i)

/-- The finite dimensional distribution condition. Every test observes a
finite list of actual lattice coordinates at arbitrary real times. -/
def FiniteLaws {E : Type*} [MeasurableSpace E] (P : Measure Ω) (U : Ω → Cells D)
    (Q : Measure E) (W : E → Cells D) : Prop :=
  ∀ J : Finset (↥D × ℝ≥0),
    P.map (fun ω (j : J) => U ω j.val.1 j.val.2) =
      Q.map (fun p (j : J) => W p j.val.1 j.val.2)

theorem law_of_finite {E : Type*} [MeasurableSpace E] {Q : Measure E}
    {U : Ω → Cells D} {W : E → Cells D} (hu : Measurable U) (hw : Measurable W)
    (h : FiniteLaws P U Q W) : P.map U = Q.map W := by
  have he : P.map (flatten ∘ U) = Q.map (flatten ∘ W) := by
    apply IsProjectiveLimit.unique (α := fun _ : ↥D × ℝ≥0 => ℝ)
      (P := fun J => P.map (fun ω (j : J) => U ω j.val.1 j.val.2))
    · intro J
      rw [Measure.map_map (Finset.measurable_restrict J) ((flatten_meas D).comp hu)]
      rfl
    · intro J
      rw [Measure.map_map (Finset.measurable_restrict J) ((flatten_meas D).comp hw)]
      exact (h J).symm
  have hh := congrArg (Measure.map (expand (D := D))) he
  rw [Measure.map_map (expand_meas D) ((flatten_meas D).comp hu),
    Measure.map_map (expand_meas D) ((flatten_meas D).comp hw)] at hh
  exact hh

#check visiblePRM
#print axioms visiblePRM
#check raw_version
#print axioms raw_version
#check unit_raw
#print axioms unit_raw
#check whole_reference
#print axioms whole_reference
#check reference_exists
#print axioms reference_exists
#check reference_unique
#print axioms reference_unique
#check law_of_finite
#print axioms law_of_finite
end SHEUnified.G20Desc
end
