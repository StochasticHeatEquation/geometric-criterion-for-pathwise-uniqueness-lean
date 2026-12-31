import Unified.Local17.NarrowAccess
import Unified.Local17.ScaledDrivers
import Unified.Local17.LateChain
-- Exact replay of Unified.Local19.ManyPairBind at b9b356a4d.
import Unified.Local17.Pin19ManyPairBind

open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal ContDiff

noncomputable section
namespace Unified.Local17.Physical

universe v

/-- Pull back a given finite-test neighborhood at the physical split time.
The same access probability works for any subsequent finite error budget.
The terminal event and the two kinds of failures remain arbitrary. -/
theorem physical_pair_access {K : Law} {α γ k b L δ : ℝ}
    (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) (1/16))
    (access : zoomAccess K k b) (hL : 0 < L) (hne : (lateBox L).Nonempty)
    {η : FM} (hη : η ≠ 0) {n : ℕ} (g : Fin n → ℝ → ℝ)
    (smooth : ∀ i, ContDiff ℝ ∞ (g i)) (supp : ∀ i, HasCompactSupport (g i))
    (hd : 0 < δ) :
    let π : State := ⟨focus b k 0 η, Rescale.focusNonzero hb.1 k 0 hη⟩
    let O := focus b k 0 ⁻¹' neighborhood g π δ
    let P := K (1-b).toNNReal
    let Q := K b.toNNReal
    MeasurableSet O ∧ η ∈ O ∧ IsMarkovKernel Q ∧
    (∀ μ ∈ lateBox L, IsProbabilityMeasure (P μ)) ∧
    (∀ μ ∈ lateBox L, K 1 μ = (P μ).bind Q) ∧
    ∃ p : ℝ, 0 < p ∧ (∀ μ ∈ lateBox L, p ≤ (P μ).real O) ∧
      ∀ (m : ℕ) (E regular : Set FM) (badSite occupied : Fin m → Set FM)
        (a d : FM → Fin m → ℝ), MeasurableSet E →
        (∀ ξ ∈ O, ∀ i, (Q ξ).real (badSite i) ≤ a ξ i) →
        (∀ ξ ∈ O, ∀ i, (Q ξ).real (occupied i) ≤ d ξ i) →
        (∀ ξ ∈ O, ∑ i, (a ξ i + d ξ i) ≤ 1/2) →
        (∀ ξ ∈ O, ∀ᵐ ν ∂Q ξ, ν ∈ regular) →
        (∀ ν ∈ regular, (∀ i, ν ∉ badSite i) → (∀ i, ν ∉ occupied i) → ν ∈ E) →
        0 < p/2 ∧ (∀ μ ∈ lateBox L, p/2 ≤ (K 1 μ).real E) ∧
          p/2 ≤ sInf ((fun μ => (K 1 μ).real E) '' lateBox L) := by
  intro π O P Q
  obtain ⟨starts,unit,_⟩ := actual_states actual
  let _ : ∀ t, IsMarkovKernel (K t) := atStart.markov starts
  have prob (μ : FM) (_ : μ ∈ lateBox L) : IsProbabilityMeasure (P μ) := by
    unfold P
    infer_instance
  have mq : IsMarkovKernel Q := atStart.markov starts _
  have step (μ : FM) (_ : μ ∈ lateBox L) : K 1 μ = (P μ).bind Q := by
    have h := (unit μ).2.1 (1-b).toNNReal b.toNNReal
    rw [← Real.toNNReal_add (sub_nonneg.mpr (by linarith [hb.2] : b ≤ 1)) hb.1.le,
      sub_add_cancel,Real.toNNReal_one] at h
    exact h
  have mo : MeasurableSet O := by
    apply focus_meas b k 0
    unfold neighborhood
    rw [ofPred_and,ofPred_forall]
    refine (measurableSet_lt (continuous_abs.measurable.comp
      ((moment_meas (by norm_num : (0:ℝ)<128)).sub measurable_const)) measurable_const).inter ?_
    apply MeasurableSet.iInter
    intro i
    let T : Kernel FM ℝ := ⟨fun μ => (μ : Measure ℝ),measurable_subtypeVal⟩
    have mt : Measurable (fun μ : FM => ∫ x, g i x ∂(μ : Measure ℝ)) :=
      ((smooth i).continuous.stronglyMeasurable.integral_kernel (κ:=T)).measurable
    exact measurableSet_lt (continuous_abs.measurable.comp (mt.sub measurable_const)) measurable_const
  have mem : η ∈ O := by
    change π.val ∈ neighborhood g π δ
    exact ⟨by simpa [Y] using hd,fun i => by simpa [test] using hd⟩
  have lift (μ : FM) (hμ : μ ∈ lateBox L) : ∃ y ∈ box Y Z L, y.val = μ :=
    region_state hL ⟨hμ.2,hμ.1⟩
  obtain ⟨μ,hμ⟩ := hne
  obtain ⟨x,hx,_⟩ := lift μ hμ
  obtain ⟨p,hp,bound⟩ := access L hL ⟨x,hx⟩ π n g smooth supp δ hd
  have reach (ν : FM) (hν : ν ∈ lateBox L) : p ≤ (P ν).real O := by
    have _ := prob ν hν
    have he : ENNReal.ofReal p ≤ P ν O := by
      obtain ⟨y,hy,rfl⟩ := lift ν hν
      exact bound y hy
    have h := ENNReal.toReal_mono (measure_ne_top (P ν) O) he
    rwa [ENNReal.toReal_ofReal hp.le] at h
  refine ⟨mo,mem,mq,prob,step,p,hp,reach,?_⟩
  intro m E regular badSite occupied a d me hs ho budget full hit
  exact Unified.Local19.many_pair_bind m L (box:=lateBox) ⟨μ,hμ⟩
    (K:=K) (P:=P) (Q:=Q) mo me prob step hp reach hs ho budget full hit

end Unified.Local17.Physical

#check Unified.Local17.Physical.physical_pair_access
#print axioms Unified.Local17.Physical.physical_pair_access
