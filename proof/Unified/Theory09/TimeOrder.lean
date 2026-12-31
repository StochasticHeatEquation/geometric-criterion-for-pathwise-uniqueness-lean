import Unified.Theory09.TimeSimple
import Unified.BridgeSolution

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {N M : Measure Point} [SFinite N] [SFinite M] {f g : Point → ℝ}

def earlier (N : Measure Point) (f : Point → ℝ) (t : ℝ≥0) :=
  ∫ p in {p : Point | p.1 < t}, f p ∂N

def throughTime (N : Measure Point) (f : Point → ℝ) (t : ℝ≥0) :=
  ∫ p in {p : Point | p.1 ≤ t}, f p ∂N

/-- The diagonal goes in the first term. Fubini provides integrability
of both coefficient integrals even for signed fields. -/
theorem time_order (hf : Integrable f N) (hg : Integrable g M) :
    Integrable (fun q : Point => throughTime N f q.1 * g q) M ∧
    Integrable (fun p : Point => earlier M g p.1 * f p) N ∧
    (∫ p, f p ∂N) * (∫ q, g q ∂M) =
      (∫ q : Point, throughTime N f q.1 * g q ∂M) +
      (∫ p : Point, earlier M g p.1 * f p ∂N) := by
  let s := {z : Point × Point | z.1.1 ≤ z.2.1}
  have hs : MeasurableSet s := measurableSet_le measurable_fst.fst measurable_snd.fst
  let H := fun z : Point × Point => f z.1 * g z.2
  have hi : Integrable H (N.prod M) := hf.mul_prod hg
  have h₁ := hi.indicator hs
  have h₂ := hi.indicator hs.compl
  have e₁ : (fun q => ∫ p, s.indicator H (p,q) ∂N) =
      fun q : Point => throughTime N f q.1 * g q := by
    funext q
    rw [throughTime,← integral_mul_const,← integral_indicator
      (measurableSet_le measurable_fst measurable_const)]
    rfl
  have e₂ : (fun p => ∫ q, sᶜ.indicator H (p,q) ∂M) =
      fun p : Point => earlier M g p.1 * f p := by
    funext p
    rw [earlier,← integral_mul_const,← integral_indicator
      (measurableSet_lt measurable_fst measurable_const)]
    apply integral_congr_ae
    filter_upwards with q
    simp only [s,H,indicator,mem_compl_iff,mem_ofPred_eq,not_le,mul_comm (g q)]
  rw [← e₁,← e₂]
  refine ⟨h₁.integral_prod_right,h₂.integral_prod_left,?_⟩
  rw [← integral_prod_symm _ h₁,← integral_prod _ h₂,← integral_add h₁ h₂,
    ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : p ∈ s <;> simp [h,H]

omit [SFinite N] in
theorem through_split (hf : Integrable f N) (t : ℝ≥0) :
    throughTime N f t = earlier N f t + ∫ p in {p : Point | p.1 = t}, f p ∂N := by
  simpa only [throughTime,earlier,univ_inter] using
    integral_fibre (hf.integrableOn (s := univ)) MeasurableSet.univ t

omit [SFinite N] in
theorem earlier_left (hf : Integrable f N) (t : ℝ≥0) :
    Tendsto (throughTime N f) (𝓝[<] t) (𝓝 (earlier N f t)) := by
  unfold throughTime
  simpa only [earlier,univ_inter] using
    integral_before (hf.integrableOn (s := univ)) t

theorem through_intensity {a : Index} (hf : Integrable f (intensity a)) (t : ℝ≥0) :
    throughTime (intensity a) f t = earlier (intensity a) f t := by
  rw [through_split hf,setIntegral_measure_zero _ (time_fibre_null a t),add_zero]

def simpleTimes (N : Measure Point) : Prop :=
  ∀ᵐ p ∂N, N {p} = 1 ∧ N {q : Point | q.1 = p.1} ≤ 1

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}

theorem sample_simple (D : MarkedPRM a P F) : ∀ᵐ ω ∂P, simpleTimes (D.N ω) := by
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [time_simple D,D.unit_atoms,hz] with ω ht hω hz'
  filter_upwards [hω,measure_eq_zero_iff_ae_notMem.mp hz'] with p hp hp'
  have h₁ := ht p.1 (lt_of_le_of_ne bot_le (Ne.symm hp'))
  exact ⟨le_antisymm ((measure_mono (singleton_subset_iff.mpr rfl)).trans h₁) hp,h₁⟩

omit [SFinite N] in
theorem simple_jump (hs : simpleTimes N) (hf : Integrable f N) :
    ∀ᵐ p ∂N, throughTime N f p.1 = earlier N f p.1 + f p := by
  filter_upwards [hs] with p hp
  let A := {q : Point | q.1 = p.1}
  have hsub : {p} ⊆ A := singleton_subset_iff.mpr rfl
  have he : A =ᵐ[N] ({p} : Set Point) := by
    have hz : N (A \ {p}) = 0 := by
      rw [measure_sdiff hsub (measurableSet_singleton p).nullMeasurableSet
        (by rw [hp.1]; simp),hp.1]
      exact tsub_eq_zero_of_le hp.2
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with q hq
    exact ⟨fun h => Classical.byContradiction fun h' => hq ⟨h,h'⟩,fun h => hsub h⟩
  rw [through_split hf,Measure.restrict_congr_set he,Measure.restrict_singleton,hp.1,
    one_smul,integral_dirac]

end Unified.Theory09
