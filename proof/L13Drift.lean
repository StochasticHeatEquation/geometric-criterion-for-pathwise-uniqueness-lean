import L13NoiseContinuous

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Conv
namespace AnyRank.Caps
open scoped AnyRank.Stability
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16.Unique
open OrderChain.Analytic (domProof diagonal domination)
open OrderChain.Rank (H)
open AnyRank.Innovations (Solution)
set_option maxHeartbeats 750000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {v v' b : ScalarField Ω} {D E : Domain}
  {L : ℝ} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {hD : ValidDomain D} {hE : ValidDomain E}
  {N : ℕ} {β : Fin N → ℝ≥0 → Ω → ℝ} {e : Fin N → ℝ → ℝ}
  {g k : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H}


variable {B : Brownian P F β} {hs : Smooth e} {he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C}
  {σ : Ω → ℝ≥0} {w w' : ScalarField Ω} {Z : ℝ≥0 → Ω → H}
open OrderChain.Spatial (heat source)
open AnyRank.Refinement (Time Ito innovation)

open OrderChain.Analytic (op op_comp mask time_limit)
open AnyRank.Refinement (Closed Random part part_ae applyTime)
open AnyRank.Innovations (sqnorm)
variable {R : Profile} {W : Driver P F R} {s : ℝ≥0}

variable {u : ℕ → ℝ≥0} {U : Set ℝ} {n : ℕ}
  {c : ℝ≥0 → Fin R.width → Time P}


open OrderChain.Spatial (heat_contract heat_meas)
variable {f : ℝ → H}

def drift (hD : ValidDomain D) (s t : ℝ≥0) (f : ℝ → H) :=
  source (domProof D hD) (s:ℝ) (t:ℝ) f

lemma drift_eq (hD : ValidDomain D) (s t : ℝ≥0) (f : ℝ → H) :
    drift hD s t f = ∫ r in Ioc (s:ℝ) (t:ℝ), op hD r.toNNReal t (f r) := by
  simp only [drift,OrderChain.Spatial.source,Real.toNNReal_coe,op]

def Regular (T : ℝ≥0) (f : ℝ → H) :=
  Measurable f ∧ MemLp f 2 (volume.restrict (Ioc (0:ℝ) (T:ℝ)))

lemma Regular.mem (h : Regular T f) (hD : ValidDomain D) (a b : ℝ≥0) (hb : b ≤ T) (t : ℝ≥0) :
    IntegrableOn (fun r : ℝ => op hD r.toNNReal t (f r)) (Ioc (a:ℝ) (b:ℝ)) := by
  have hh := (h.2.integrable (by norm_num)).norm
  exact (hh.mono_measure (Measure.restrict_mono
    (Ioc_subset_Ioc a.coe_nonneg (NNReal.coe_le_coe.mpr hb)) le_rfl)).mono'
      (heat_meas _ _ measurable_real_toNNReal h.1).aestronglyMeasurable
      (Eventually.of_forall fun _ => heat_contract _ _ _ _)

theorem drift_split (h : Regular T f) (hD : ValidDomain D) (hs : s ≤ t) (ht : t ≤ T) :
    drift hD 0 t f = op hD s t (drift hD 0 s f) + drift hD s t f := by
  simp only [drift_eq]
  have hi : Disjoint (Ioc ((0:ℝ≥0):ℝ) (s:ℝ)) (Ioc (s:ℝ) (t:ℝ)) :=
    Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  have he := setIntegral_union hi measurableSet_Ioc (h.mem hD 0 s (hs.trans ht) t)
    (h.mem hD s t ht t)
  rw [Ioc_union_Ioc_eq_Ioc (show ((0:ℝ≥0):ℝ) ≤ (s:ℝ) from s.coe_nonneg) (NNReal.coe_le_coe.mpr hs)] at he
  rw [he,← (op hD s t).integral_comp_comm (h.mem hD 0 s (hs.trans ht) s)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  exact (op_comp hD (Real.toNNReal_le_iff_le_coe.mpr hr.2) hs _).symm

def activeDrift (hD : ValidDomain D) (t : ℝ≥0) (f : ℝ → H) (r : ℝ) :=
  (Ioc (0:ℝ) (t:ℝ)).indicator (fun a => op hD a.toNNReal t (f a)) r

lemma drift_active (hD : ValidDomain D) (f : ℝ → H) (ht : t ≤ T) :
    drift hD 0 t f = ∫ r in Ioc (0:ℝ) (T:ℝ), activeDrift hD t f r := by
  rw [drift_eq,NNReal.coe_zero]
  unfold activeDrift
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset
    (Ioc_subset_Ioc le_rfl (NNReal.coe_le_coe.mpr ht))]

lemma drift_limit (h : Regular T f) (hD : ValidDomain D) (ht : t ≤ T)
    (hu : ∀ n, u n ≤ T) (hl : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n => drift hD 0 (u n) f) atTop (𝓝 (drift hD 0 t f)) := by
  simp_rw [fun n => drift_active hD f (hu n),drift_active hD f ht]
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    ((heat_meas (domProof D hD) (u n) measurable_real_toNNReal h.1).indicator
      measurableSet_Ioc).aestronglyMeasurable) (h.2.integrable (by norm_num)).norm ?_ ?_
  · intro n
    filter_upwards with r
    by_cases hr : r ∈ Ioc (0:ℝ) (u n:ℝ)
    · rw [activeDrift,indicator_of_mem hr]
      exact heat_contract _ _ _ _
    rw [activeDrift,indicator_of_notMem hr,norm_zero]
    exact norm_nonneg _
  have hp : ∀ᵐ r ∂volume, r ≠ (t:ℝ) := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae hp,ae_restrict_mem measurableSet_Ioc] with r hr hr'
  rcases lt_or_gt_of_ne hr with h'|h'
  · have h₀ := (Real.toNNReal_lt_iff_lt_coe hr'.1.le).mpr h'
    have h₁ := hl.eventually (lt_mem_nhds h₀)
    have hh := time_limit hD (f r) h₀.le (Or.inl h₀) hl (h₁.mono fun _ h => le_of_lt h)
    rw [activeDrift,indicator_of_mem (show r ∈ Ioc (0:ℝ) (t:ℝ) from ⟨hr'.1,h'.le⟩)]
    refine hh.congr' ?_
    filter_upwards [h₁] with k hk
    rw [activeDrift,indicator_of_mem (show r ∈ Ioc (0:ℝ) (u k:ℝ) from
      ⟨hr'.1,Real.toNNReal_le_iff_le_coe.mp (le_of_lt hk)⟩)]
    <;> rfl
  rw [activeDrift,indicator_of_notMem (show r ∉ Ioc (0:ℝ) (t:ℝ) from fun z => h'.not_ge z.2)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [((NNReal.continuous_coe.tendsto t).comp hl).eventually
    (gt_mem_nhds h')] with k hk
  rw [activeDrift,indicator_of_notMem (show r ∉ Ioc (0:ℝ) (u k:ℝ) from fun z => (not_le.mpr hk) z.2)]

end AnyRank.Caps
#print axioms AnyRank.Caps.drift_split
#print axioms AnyRank.Caps.drift_limit
