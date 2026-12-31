import L08Compact.SignedMildDual14
import Unified.TailProjected
import Mathlib.MeasureTheory.Measure.GiryMonad
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
namespace DotCMCompact.SignedMild
open Unified Unified.Gaussian Unified.Mild Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {α : Stable.Index} {D : MarkedPRM α P F}
    {a : ℝ≥0 → Ω → ℝ → ℝ}

def testedCoeff (a : ℝ≥0 → Ω → ℝ → ℝ) (f : Test) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  f (s,y) * a s ω y

def testedMark (a : ℝ≥0 → Ω → ℝ → ℝ) (f : Test) :=
  markedSlice (fun ω s y => testedCoeff a f s ω y) 0 1 univ

theorem tested_pred (p : Tail.Pred F a) (hf : Measurable f) :
    Tail.Pred F (testedCoeff a f) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => z.1.1) :=
    (SheTheorem.Picard.predictable_time (F:=F)).comp measurable_fst
  exact (hf.comp (ht.prodMk measurable_snd)).mul p

theorem tested_clock (q : ℝ) (hq : 0 < q) {f : Test} {B : ℝ}
    (hb : ∀ z, ‖f z‖ ≤ B) (ω : Ω) :
    Tail.clock q 0 1 (testedCoeff a f) ω ≤ ENNReal.ofReal B ^ q * Tail.clock q 0 1 a ω := by
  have hfin := ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.ofReal_ne_top (r:=B))
  unfold Tail.clock
  rw [← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono
  intro s
  dsimp only
  rw [← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono
  intro y
  simp only [testedCoeff,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow
    (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb _)) hq.le) zero_le

theorem tested_finite (p : Tail.Pred F a)
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 a ω ≠ ∞) {f : Test} (hg : Good f) :
    ∀ᵐ ω ∂P, amplitudeClock α (fun ω s y => testedCoeff a f s ω y) 0 1 ω < ∞ := by
  obtain ⟨_,B,hB⟩ := hg
  filter_upwards [hf] with ω hω
  rw [amplitudeClock_eq]
  have hα := zero_lt_one.trans α.property.1
  exact (tested_clock α.val hα hB ω).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hα.le ENNReal.ofReal_ne_top)
      (lt_top_iff_ne_top.mpr hω))

theorem tested_exists (D : MarkedPRM α P F) (p : Tail.Pred F a)
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 a ω ≠ ∞) {f : Test} (hg : Good f) :
    ∃ I, Compensated D (testedMark a f) I ∧
      Measurable (Function.uncurry I) ∧ ∀ ω, IsCadlag (fun t => I t ω) := by
  obtain ⟨I,hI,_,hm,hc⟩ := D.exists_slice (H:=fun ω s y => testedCoeff a f s ω y)
    (tested_pred p hg.1) MeasurableSet.univ (tested_finite p hf hg)
  exact ⟨I,hI,hm,hc⟩

theorem tested_add (a : ℝ≥0 → Ω → ℝ → ℝ) (f g : Test) :
    testedMark a (f+g) = testedMark a f + testedMark a g := by
  ext z
  by_cases hz : z.2 ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1
  · simp only [testedMark,markedSlice,indicator_of_mem hz,testedCoeff,Pi.add_apply,add_mul]
  · simp only [testedMark,markedSlice,indicator_of_notMem hz,Pi.add_apply,add_zero]

theorem tested_dom (p : Tail.Pred F a)
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 a ω ≠ ∞) (B : ℝ) :
    LocalCost α P (testedMark a (fun _ => B)) :=
  localCost_slice (H:=fun ω s y => testedCoeff a (fun _ => B) s ω y)
    (tested_pred p (f:=fun _ => B) measurable_const) univ
    (tested_finite p hf ⟨measurable_const,‖B‖,fun _ => le_rfl⟩)

theorem tested_bound (a : ℝ≥0 → Ω → ℝ → ℝ) {f : Test} {B : ℝ}
    (hb : ∀ z, ‖f z‖ ≤ B) (z : Ω × Point) :
    |testedMark a f z| ≤ |testedMark a (fun _ => B) z| := by
  by_cases hz : z.2 ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1
  · simp only [testedMark,markedSlice,indicator_of_mem hz,testedCoeff,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((hb _).trans (le_abs_self _)) (abs_nonneg _)) (abs_nonneg _)
  · simp only [testedMark,markedSlice,indicator_of_notMem hz,abs_zero,le_refl]

theorem tested_limit (a : ℝ≥0 → Ω → ℝ → ℝ) {f : ℕ → Test} {g : Test}
    (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) (z : Ω × Point) :
    Tendsto (fun n => testedMark a (f n) z) atTop (𝓝 (testedMark a g z)) := by
  by_cases hz : z.2 ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1
  · simpa only [testedMark,markedSlice,indicator_of_mem hz,testedCoeff] using
      ((hl (z.2.1,z.2.2.1)).mul tendsto_const_nhds).mul tendsto_const_nhds
  · simp only [testedMark,markedSlice,indicator_of_notMem hz]
    exact tendsto_const_nhds

variable (S : Ω → FiniteMeasure (ℝ≥0 × ℝ))
def sourceTest (S : Ω → FiniteMeasure (ℝ≥0 × ℝ)) (f : Test) (ω : Ω) :=
  ∫ z, f z ∂(S ω).toMeasure

theorem source_integrable {f : Test} (hf : Good f) (ω : Ω) :
    Integrable f (S ω).toMeasure := by
  obtain ⟨hm,B,hB⟩ := hf
  exact (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ hB)

theorem source_meas (hS : Measurable (fun ω => (S ω).toMeasure)) {f : Test}
    (hf : Good f) : Measurable (sourceTest S f) := by
  have hp := (Measure.measurable_lintegral hf.1.ennreal_ofReal).comp hS
  have hn := (Measure.measurable_lintegral hf.1.neg.ennreal_ofReal).comp hS
  have he : sourceTest S f =
      fun ω => ENNReal.toReal (∫⁻ z, ENNReal.ofReal (f z) ∂(S ω).toMeasure) -
        ENNReal.toReal (∫⁻ z, ENNReal.ofReal (-f z) ∂(S ω).toMeasure) :=
    funext fun ω => integral_eq_lintegral_pos_part_sub_lintegral_neg_part (source_integrable S hf ω)
  rw [he]
  exact hp.ennreal_toReal.sub hn.ennreal_toReal

theorem source_limit {f : ℕ → Test} {g : Test} {B : ℝ}
    (hm : ∀ n, Measurable (f n)) (hb : ∀ n z, ‖f n z‖ ≤ B)
    (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) (ω : Ω) :
    Tendsto (fun n => sourceTest S (f n) ω) atTop (𝓝 (sourceTest S g ω)) :=
  tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ (hb n))
      (ae_of_all _ hl)

theorem stable_linear (D : MarkedPRM α P F) (p : Tail.Pred F a)
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 a ω ≠ ∞)
    (hS : Measurable (fun ω => (S ω).toMeasure)) :
    ∃ J, Linear P J ∧ ∀ f, Good f →
      ∃ I, Compensated D (testedMark a f) I ∧
        (J f =ᵐ[P] fun ω => I 1 ω + sourceTest S f ω) := by
  classical
  have hex (f : Test) : ∃ I, Good f →
      Compensated D (testedMark a f) I ∧ Measurable (Function.uncurry I) := by
    by_cases hg : Good f
    · obtain ⟨I,hI,hm,_⟩ := tested_exists D p hf hg
      exact ⟨I,fun _ => ⟨hI,hm⟩⟩
    · exact ⟨0,fun he => (hg he).elim⟩
  choose I hi using hex
  have hadd {f g : Test} (hf' : Good f) (hg : Good g) :
      I (f+g) 1 =ᵐ[P] I f 1 + I g 1 := by
    have ha := ((hi f hf').1.add (hi g hg).1)
    rw [← tested_add] at ha
    filter_upwards [(hi _ (hf'.add hg)).1.unique ha] with ω hw
    exact hw 1
  refine ⟨fun f ω => I f 1 ω + sourceTest S f ω,⟨?_,?_,?_⟩,
    fun f hg => ⟨I f,(hi f hg).1,EventuallyEq.rfl⟩⟩
  · have hz : Good 0 := ⟨measurable_const,0,fun z => by simp⟩
    have he := hadd hz hz
    rw [zero_add] at he
    filter_upwards [he] with ω hw
    have hz' : I 0 1 ω = 0 := (add_left_cancel ((add_zero _).trans hw)).symm
    simp [sourceTest,hz']
  · intro f g hf' hg
    filter_upwards [hadd hf' hg] with ω hw
    change I (f+g) 1 ω + sourceTest S (f+g) ω =
      I f 1 ω + sourceTest S f ω + (I g 1 ω + sourceTest S g ω)
    rw [hw,Pi.add_apply]
    unfold sourceTest
    simp only [Pi.add_apply]
    rw [integral_add (source_integrable S hf' ω) (source_integrable S hg ω)]
    ring
  · intro f g B hm hb hg hl
    have ht := Compensated.dominated (fun n => (hi (f n) ⟨hm n,B,hb n⟩).1)
      (hi g hg).1 (tested_dom p hf B) (fun n => tested_bound a (hb n)) (tested_limit a hl) 1
    have hmeas (n : ℕ) : AEStronglyMeasurable (fun ω => I (f n) 1 ω + sourceTest S (f n) ω) P :=
      (((hi (f n) ⟨hm n,B,hb n⟩).2.comp (measurable_const.prodMk measurable_id)).add
        (source_meas S hS ⟨hm n,B,hb n⟩)).aestronglyMeasurable
    apply (exists_seq_tendstoInMeasure_atTop_iff hmeas).mpr
    intro ns hns
    obtain ⟨ns',hns',ha⟩ := (ht.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ns',hns',?_⟩
    filter_upwards [ha] with ω hw
    exact hw.add ((source_limit S hm hb hl ω).comp (hns.tendsto_atTop.comp hns'.tendsto_atTop))

end DotCMCompact.SignedMild
#print axioms DotCMCompact.SignedMild.stable_linear
