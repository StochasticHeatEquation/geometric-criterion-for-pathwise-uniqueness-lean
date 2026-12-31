import Unified.Theory09.JumpTaylor
import Unified.ClockHeat

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

open Laplace

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}

variable {v : Ω × Point → ℝ} {R : ℝ → ℝ → ℝ} {C : ℝ} {I : ℝ≥0 → Ω → ℝ}

theorem cost_on_marks (hi : Compensated D v I) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ M ∈ ({D.N ω,intensity a} : Set (Measure Point)),
      IntegrableOn (fun p => (Stable.cost (v (ω,p))).toReal) (before t) M := by
  have hp : MarkedPredictable F (fun z => (Stable.cost (v z)).toReal) :=
    cost_cont.measurable.ennreal_toReal.comp hi.predictable
  have h₁ : LocalOne a P (fun z => (Stable.cost (v z)).toReal) := by
    intro t
    simpa only [spent,← ofReal_norm,Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (cost_finite _)] using hi.localCost t
  filter_upwards [ae_all_iff.mpr fun n : ℕ => D.integrable_N hp h₁ n,
    ae_all_iff.mpr fun n : ℕ => h₁.integrable hp n] with ω hn hc t M hM
  obtain ⟨n,ht⟩ := exists_nat_gt t
  have hs : before t ⊆ {p : Point | p.1 ≤ (n:ℝ≥0)} := fun _ h => le_trans h ht.le
  rcases hM with rfl|h
  · exact (hn n).mono_set hs
  · rw [mem_singleton_iff] at h
    subst M
    exact (hc n).mono_set hs

def removesBand (a : Index) (v : Ω × Point → ℝ) (ω : Ω) (y : Point → ℝ)
    (R : ℝ → ℝ → ℝ) (t : ℝ≥0) (M : Measure Point) : Prop :=
  IntegrableOn (fun p => R (y p) (v (ω,p))) (before t) M ∧
  Tendsto (fun n => ∫ p in before t,
    |R (y p) (trunc (exhaustion a) Nat.cast v n (ω,p)) - R (y p) (v (ω,p))| ∂M)
      atTop (𝓝 0)

theorem remove_error (hp : MarkedPredictable F v) {ω : Ω} {y : Point → ℝ}
    (hy : Measurable y) (hr : Continuous (Function.uncurry R))
    (hb : ∀ p, ‖R (y p) (v (ω,p))‖ ≤ C * (Stable.cost (v (ω,p))).toReal)
    (hn : ∀ n p, ‖R (y p) (trunc (exhaustion a) Nat.cast v n (ω,p))‖ ≤
      C * (Stable.cost (v (ω,p))).toReal) {t : ℝ≥0} {M : Measure Point}
    (hi : IntegrableOn (fun p => (Stable.cost (v (ω,p))).toReal) (before t) M) :
    removesBand a v ω y R t M := by
  have hu := canonical hp a
  have hm : Measurable (fun p => R (y p) (v (ω,p))) :=
    hr.measurable.comp (hy.prodMk (hp.measurable.comp measurable_prodMk_left))
  have h := hi.integrable.const_mul C
  refine ⟨h.mono' hm.aestronglyMeasurable (ae_of_all _ hb),?_⟩
  have he : (0:ℝ) = ∫ _ in before t, (0:ℝ) ∂M := by simp
  rw [he]
  refine tendsto_integral_of_dominated_convergence _ ?_ (h.add h) ?_ ?_
  · intro n
    have hn' : Measurable (fun p => R (y p) (trunc (exhaustion a) Nat.cast v n (ω,p))) :=
      hr.measurable.comp (hy.prodMk ((hu.finite n).pred.measurable.comp measurable_prodMk_left))
    exact (continuous_abs.measurable.comp (hn'.sub hm)).aestronglyMeasurable
  · exact fun n => ae_of_all _ fun p => by
      rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
      exact (norm_sub_le ..).trans (add_le_add (hn n p) (hb p))
  · refine ae_of_all _ fun p => ?_
    have hlim : Tendsto (fun n => R (y p) (trunc (exhaustion a) Nat.cast v n (ω,p)))
        atTop (𝓝 (R (y p) (v (ω,p)))) :=
      (hr.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (hu.lim (ω,p)))
    simpa using (hlim.sub_const (R (y p) (v (ω,p)))).abs

omit m in
theorem beforeMark_meas {ω : Ω} (h : IsCadlag (fun s => X s ω)) (hf : Gaussian.IsTest f) :
    Measurable (beforeMark X f ω) := by
  have hm := (Clock.measurable_left_read h (pair_cont hf)).comp
    (NNReal.continuous_coe.measurable.comp (show Measurable (fun p : Point => p.1) from measurable_fst))
  unfold beforeMark
  simpa only [Function.comp_def,Real.toNNReal_coe] using hm

end Unified.Theory09
