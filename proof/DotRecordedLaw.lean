import DotRecordedCells

/-! Joint weak convergence in the entire observation space. The induction
is the finite-coordinate argument of G23FixedProjection generalized from
a single solution to an arbitrary Polish auxiliary coordinate, including
all density, driver and count coordinates. -/
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace DotIntegrals.Recorded
open SHEClosed.Actual.Limit
open TopologicalSpace
variable {E : Type*} [TopologicalSpace E] {a : ℝ} {N : ℕ}
    {u : E → Plane → ℝ} {D : E → ArrayR} {idx : Record}

/-- Any continuous strong L^a observation and any bounded Borel multiplier. -/
theorem read_lp (ha : 1 ≤ a) [Fact (1 ≤ ENNReal.ofReal a)]
    {f : E → Lp ℝ (ENNReal.ofReal a) (Clock.spaceTime N)} (hf : Continuous f)
    {g : Plane → ℝ} (hm : Measurable g) {M : ℝ} (hb : ∀ z, ‖g z‖ ≤ M) :
    Read a N (fun x z => g z * f x z) := by
  have h0 := zero_lt_one.trans_le ha
  have hu (x : E) : Measurable (fun z => g z * f x z) :=
    hm.mul (Lp.stronglyMeasurable _).measurable
  refine ⟨ha,hu,?_,?_⟩
  · intro x
    have hi : MemLp (fun z => g z * f x z) (ENNReal.ofReal a) (Clock.spaceTime N) := by
      refine (Lp.memLp (f x)).of_le_mul (c:=M) (hu x).aestronglyMeasurable ?_
      filter_upwards with z
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)
    have h := (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr h0).ne'
      ENNReal.ofReal_ne_top (hu x).aestronglyMeasurable).mp hi
    rw [ENNReal.toReal_ofReal h0.le] at h
    exact h.ne
  · intro x
    have hc : Tendsto (fun y => edist (f y) (f x)) (𝓝 x) (𝓝 0) := by
      simpa only [edist_self] using ((hf.tendsto x).edist (tendsto_const_nhds (x:=f x)))
    have ht := ENNReal.Tendsto.const_mul hc
      (Or.inr (show ENNReal.ofReal M ≠ ∞ from ENNReal.ofReal_ne_top))
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
    intro y
    change gap a N (fun z => g z * f y z) (fun z => g z * f x z) ≤
      ENNReal.ofReal M * edist (f y) (f x)
    rw [Lp.edist_def]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hu y).sub (hu x)).aestronglyMeasurable ?_ _
    filter_upwards with z
    simp only [Pi.sub_apply,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

variable [MeasurableSpace E] [BorelSpace E] [MetrizableSpace E]
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ n, Ωn n → E} {L : Ω → E} {ι : Type}

def Proxies (Pn : ∀ n, Measure (Ωn n)) (P : Measure Ω)
    (X : ∀ n, Ωn n → E) (L : Ω → E) (Y : ∀ n, Ωn n → ℝ) (Z : Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ f : E → ℝ, Continuous f ∧
    (∀ᶠ n in atTop, Pn n {ω | ε < |Y n ω - f (X n ω)|} ≤ η) ∧
    P {ω | ε < |Z ω - f (L ω)|} ≤ η

theorem proxies {Y : ∀ n, Ωn n → ℝ} {Z : Ω → ℝ}
    (law : TendstoInDistribution X atTop L Pn P) (r : Read a N u) (hd : Continuous D)
    (risk : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ d : ℝ≥0∞, 0 < d ∧
      (∀ n, Risk (Pn n) a N idx (X n) D u (Y n) ε η d) ∧
      Risk P a N idx L D u Z ε η d) :
    Proxies Pn P X L Y Z := by
  let := metrizableSpaceMetric E
  intro ε he η hη
  obtain ⟨d,hpos,hn,hl⟩ := risk ε he η hη
  obtain ⟨K,j,hK⟩ := r.net (P.map L) hpos hpos
  let bad := {x | d ≤ gap a N (u x) (approx N K j u x)}
  have hclosed : IsClosed bad := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    exact (gap_event r.lower (r.motion x) (r.simple_motion K j x)
      (lt_of_not_ge hx)).mono fun _ hy => not_le.mpr hy
  change (P.map L) bad < d at hK
  rw [Measure.map_apply_of_aemeasurable law.aemeasurable_limit hclosed.measurableSet] at hK
  have good := eventually_lt_of_limsup_lt ((closed_limsup law hclosed).trans_lt hK)
  exact ⟨_,r.continuous_estimate hd idx K j,
    good.mono (fun n hb => hn n K j hb.le),hl K j hK.le⟩

section
variable [DecidableEq ι]
def mask (s : Finset ι) (y : ι → ℝ) (i : ι) := if i ∈ s then y i else 0

def extend (i : ι) (z : (E × (ι → ℝ)) × ℝ) : E × (ι → ℝ) :=
  (z.1.1,fun j => if j = i then z.2 else z.1.2 j)

theorem extend_cont (i : ι) : Continuous (extend (E := E) i) := by
  refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun j => ?_)
  by_cases h : j = i
  · simpa only [ite_eq_left h] using (show Continuous
      (fun z : (E × (ι → ℝ)) × ℝ => z.2) from continuous_snd)
  · simpa only [ite_eq_right h] using (show Continuous
      (fun z : (E × (ι → ℝ)) × ℝ => z.1.2 j) from
        (continuous_apply j).comp (continuous_snd.comp continuous_fst))

theorem extend_apply (i : ι) (s : Finset ι) (x : E) (y : ι → ℝ) :
    extend i ((x,mask s y),y i) = (x,mask (insert i s) y) := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases h : j = i
  · subst j; simp [extend,mask]
  · simp [extend,mask,h]
end


/-- In particular no independence of the additional integrals is needed. -/
theorem graph_many [Fintype ι] (h : TendstoInDistribution X atTop L Pn P)
    (Y : ∀ n, Ωn n → ι → ℝ) (Z : Ω → ι → ℝ)
    (hy : ∀ n i, AEMeasurable (fun ω => Y n ω i) (Pn n))
    (hz : ∀ i, AEMeasurable (fun ω => Z ω i) P)
    (happ : ∀ i, Proxies Pn P X L (fun n ω => Y n ω i) (fun ω => Z ω i)) :
    TendstoInDistribution (fun n ω => (X n ω,Y n ω)) atTop
      (fun ω => (L ω,Z ω)) Pn P := by
  classical
  have main (s : Finset ι) : TendstoInDistribution
      (fun n ω => (X n ω,mask s (Y n ω))) atTop (fun ω => (L ω,mask s (Z ω)))
      Pn P := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 (y : ι → ℝ) : mask ∅ y = 0 := by ext; simp [mask]
      simp only [h0]
      exact h.continuous_comp (show Continuous (fun x : E => (x,(0 : ι → ℝ))) from
        continuous_id.prodMk continuous_const)
    | @insert i s _ ih =>
      let := metrizableSpaceMetric (E × (ι → ℝ))
      have hi := graph_law ih (Y := fun n ω => Y n ω i) (Y' := fun ω => Z ω i)
        (fun n => hy n i) (hz i) (by
          intro ε he η hη
          obtain ⟨f,hf,hn,hl⟩ := happ i ε he η hη
          exact ⟨f ∘ Prod.fst,hf.comp continuous_fst,hn,hl⟩)
      simpa only [Function.comp_def,extend_apply] using hi.continuous_comp (extend_cont i)
  have hu (y : ι → ℝ) : mask Finset.univ y = y := by ext; simp [mask]
  simpa only [hu] using main Finset.univ


end DotIntegrals.Recorded
end
