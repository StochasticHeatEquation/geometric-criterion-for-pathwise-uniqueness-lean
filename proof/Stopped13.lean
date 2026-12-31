import Pair13
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.Refinement.Cross
open OrderChain.Rank (H)
open AnyRank.Coordinate
set_option maxHeartbeats 1200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {R : Profile} (W : Driver P F R) {s t a b : ℝ≥0}
  {x y : Ω → H} (i j : Fin R.width)

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable (σ : Ω → ℝ≥0)
  (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)))

omit [F.IsRightContinuous] in
include hσ in
lemma live_meas (r : ℝ≥0) : MeasurableSet[F r] {ω | r < σ ω} := by
  have hs := (hσ r).compl
  convert hs using 1
  ext ω
  change r < σ ω ↔ ¬ ((σ ω : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0))
  exact lt_iff_not_ge.trans WithTop.coe_le_coe.not.symm

def cutSample (d : Sample R P F s t)
    (hs : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) :
    Sample R P F s t where
  N := d.N
  time := d.time
  mono := d.mono
  first := d.first
  last := d.last
  b k i := {ω | d.time k < σ ω}.indicator (d.b k i)
  adapted k i := (d.adapted k i).indicator (live_meas σ hs _)
  mem k i := (d.mem k i).indicator (F.le _ _ (live_meas σ hs (d.time k))).nullMeasurableSet

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
lemma cut_observed (d : Sample R P F s t) (ω : Ω) (h : t ≤ σ ω) :
    observed W (cutSample σ d hσ) ω = observed W d ω := by
  change (∑ k ∈ Finset.range d.N, ∑ i, inc R W i (d.time k) (d.time (k+1)) ω •
    {ω | d.time k < σ ω}.indicator (d.b k i) ω) = _
  unfold observed
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i _
  by_cases hl : d.time k < σ ω
  · rw [indicator_of_mem (show ω ∈ {ω | d.time k < σ ω} from hl)]
  have hle : d.time (k+1) ≤ σ ω :=
    (d.mono (Finset.mem_range.mp hk)).trans (d.last.le.trans h)
  have hh := le_antisymm (step d k) (hle.trans (not_lt.mp hl))
  simp [inc,hh]

theorem ito_cross_sq {c k : Fin R.width → Time P} {v w : Ω → H}
    (hv : Ito R W s t c v) (hw : Ito R W a b k w) :
    dist (hv.mem.toLp _) (hw.mem.toLp _) ^ 2 =
       ∑ i, dist (c i) (k i) ^ 2 := by
  obtain ⟨d,hc,hy⟩ := hv.approx
  obtain ⟨e,hk,hz⟩ := hw.approx
  have hi : Tendsto (fun n => ∑ i, dist (input (d n) i) (input (e n) i) ^ 2)
      atTop (𝓝 (∑ i, dist (c i) (k i) ^ 2)) :=
    tendsto_finsetSum _ (fun i _ => ((hc i).dist (hk i)).pow 2)
  exact tendsto_nhds_unique (((hy.dist hz).pow 2).congr'
    (Eventually.of_forall fun n => distance_sq W (d n) (e n))) hi

theorem vary_interval {c : Fin R.width → Time P} {v : Ω → H}
    (hv : Ito R W s t c v) {A : Type*} {l : Filter A} {f g : A → ℝ≥0}
    {k : A → Fin R.width → Time P} {w : A → Ω → H}
    (hw : ∀ n, Ito R W (f n) (g n) (k n) (w n))
    (h : ∀ i, Tendsto (fun n => k n i) l (𝓝 (c i))) :
    Tendsto (fun n => (hw n).mem.toLp _) l (𝓝 (hv.mem.toLp _)) := by
  have hi : Tendsto (fun n => ∑ i, dist (k n i) (c i) ^ 2)
      l (𝓝 (∑ i, dist (c i) (c i) ^ 2)) :=
    tendsto_finsetSum _ (fun i _ => ((h i).dist tendsto_const_nhds).pow 2)
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hi
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Function.comp_def,dist_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Finset.sum_const_zero,Real.sqrt_zero] at hs
  exact hs.congr' (Eventually.of_forall fun n => by
    rw [← ito_cross_sq W (hw n) hv, Real.sqrt_sq dist_nonneg])

theorem converge_value {c : Fin R.width → Time P} {v : Ω → H}
    (hv : Ito R W s t c v)
    (d : ℕ → Sample R P F s t)
    (hc : ∀ i, Tendsto (fun n => input (d n) i) atTop (𝓝 (c i))) :
    Tendsto (fun n => value (d n) W) atTop (𝓝 (hv.mem.toLp _)) := by
  obtain ⟨e,he,hy⟩ := hv.approx
  have h := V20.Graph.pair_limit (pair_iso (s:=s) (t:=t) W) (d:=d) (e:=e) hc he
  have h0 : Tendsto (fun n => dist (value (d n) W) (value (e n) W)) atTop (𝓝 0) := by
    simpa using h
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h2 := tendsto_iff_dist_tendsto_zero.mp hy
  have h3 := h0.add h2
  rw [zero_add] at h3
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_triangle _ (value (e n) W) _) h3

theorem stopped_agrees {c k : Fin R.width → Time P} {v w : Ω → H}
    (hv : Ito R W s t c v) (hw : Ito R W s t k w)
    (d : ℕ → Sample R P F s t)
    (hc : ∀ i, Tendsto (fun n => input (d n) i) atTop (𝓝 (c i)))
    (hk : ∀ i, Tendsto (fun n => input (cutSample σ (d n) hσ) i) atTop (𝓝 (k i))) :
    ∀ᵐ ω ∂P, t ≤ σ ω → v ω = w ω := by
  let e := fun n => cutSample σ (d n) hσ
  obtain ⟨a,ha,h1⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (converge_value W hv d hc)).exists_seq_tendsto_ae
  obtain ⟨b,hb,h2⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((converge_value W hw e hk).comp
      ha.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h1,h2,hv.mem.coeFn_toLp,hw.mem.coeFn_toLp,
    ae_all_iff.mpr (fun n => read (d n) W),
    ae_all_iff.mpr (fun n => read (e n) W)] with ω hv' hw' hve hwe hd' he'
  intro ht
  rw [← hve,← hwe]
  apply tendsto_nhds_unique (hv'.comp hb.tendsto_atTop)
  apply hw'.congr'
  apply Eventually.of_forall
  intro n
  exact (he' (a (b n))).trans
    ((cut_observed W σ hσ _ ω ht).trans (hd' (a (b n))).symm)

theorem stopped_of_steps {c k : Fin R.width → Time P} {v : Ω → H}
    (hv : Ito R W s t c v)
    (d : ℕ → Sample R P F s t)
    (hc : ∀ i, Tendsto (fun n => input (d n) i) atTop (𝓝 (c i)))
    (hk : ∀ i, Tendsto (fun n => input (cutSample σ (d n) hσ) i) atTop (𝓝 (k i))) :
    ∃ w, Ito R W s t k w ∧ ∀ᵐ ω ∂P, t ≤ σ ω → v ω = w ω := by
  obtain ⟨w,hw⟩ := ito_of_steps W (fun n => cutSample σ (d n) hσ) hk
  exact ⟨w,hw,stopped_agrees W σ hσ hv hw d hc hk⟩

#print axioms ito_cross_sq
#print axioms vary_interval
#print axioms stopped_of_steps
#print axioms stopped_agrees
#print axioms converge_value
end AnyRank.Refinement.Cross

