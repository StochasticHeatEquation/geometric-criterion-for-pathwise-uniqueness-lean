import Unified.ConvKernel
import Unified.MildIdentities
import Unified.MildFubiniLp
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Conv

theorem source_mem (G : Mild.Source) : MemLp G.g 2 volume :=
  G.cont.memLp_of_hasCompactSupport G.supp

def test (G : Mild.Source) : Space := (source_mem G).toLp G.g

theorem test_ae (G : Mild.Source) : test G =ᵐ[volume] G.g := (source_mem G).coeFn_toLp

theorem test_pair (G : Mild.Source) (x : Space) :
    inner ℝ (test G) x = ∫ p, G.g p * x p := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [test_ae G] with p hp
  rw [Real.inner_apply,hp]

theorem atom_pair_integral (G : Mild.Source) (T v : ℝ≥0) (y : ℝ) :
    inner ℝ (test G) (atom T v y) =
      ∫ s in Ioc (v:ℝ) T, Mild.heat (G.slice s) (s-v) y := by
  let k := fun p : ℝ × ℝ => if (v:ℝ) < p.1 ∧ p.1 < (T:ℝ)
      then heatKernel (p.1 - v) (y-p.2) else 0
  have he : (fun p => G.g p * atom T v y p) =ᵐ[volume] (fun p => G.g p * k p) :=
    (EventuallyEq.rfl (f := G.g)).mul (atom_ae T v y)
  have hi : Integrable (fun p => G.g p * k p) volume :=
    ((source_mem G).integrable_mul (Lp.memLp (atom T v y))).congr he
  rw [test_pair,integral_congr_ae he]
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  rw [integral_prod _ hi,← setIntegral_congr_set Ioo_ae_eq_Ioc,← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  by_cases hs : s ∈ Ioo (v:ℝ) (T:ℝ)
  · rw [indicator_of_mem hs]
    refine Eq.trans ?_ (HeatStart.kernel_scaling (G.slice s) (sub_pos.mpr hs.1) y)
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [k,ite_eq_left (show (v:ℝ) < s ∧ s < T from hs)]
    rw [mul_comm,← neg_sub x y,heatKernel_neg]
    rfl
  · simp [k,show ¬ ((v:ℝ) < s ∧ s < T) from hs,hs]

theorem atom_pair (G : Mild.Source) (T v : ℝ≥0) (y : ℝ) (hv : 0 < v) :
    inner ℝ (test G) (atom T v y) = G.potential T (v,y) := by
  rw [atom_pair_integral,G.potential_eq T v hv]

def init (T : ℝ≥0) (μ : FiniteMeasure ℝ) : Space :=
  ∫ y, atom T 0 y ∂(μ : Measure ℝ)

private theorem int_bounded {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    (f : ℝ≥0 → ℝ → E) (hf : Continuous (Function.uncurry f))
    (hb : ∃ C : ℝ, ∀ v y, ‖f v y‖ ≤ C) (v : ℝ≥0) (μ : FiniteMeasure ℝ) :
    Integrable (f v) (μ : Measure ℝ) := by
  obtain ⟨C,hC⟩ := hb
  have hc : Continuous (f v) := hf.comp ((continuous_const (y := v)).prodMk continuous_id)
  exact (integrable_const C).mono' hc.aestronglyMeasurable (ae_of_all _ (hC v))

theorem atom_integrable (T v : ℝ≥0) (μ : FiniteMeasure ℝ) :
    Integrable (atom T v) (μ : Measure ℝ) :=
  int_bounded (E := Space) (atom T) (continuous_atom T) (atom_bdd T) v μ

theorem init_pair (G : Mild.Source) (T : ℝ≥0) (μ : FiniteMeasure ℝ) :
    inner ℝ (test G) (init T μ) = ∫ y, G.start T y ∂(μ : Measure ℝ) := by
  rw [init,← integral_inner (atom_integrable T 0 μ)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simpa only [NNReal.coe_zero,sub_zero,Mild.Source.start,Mild.Source.initial] using atom_pair_integral G T 0 y

theorem init_ae (T : ℝ≥0) (μ : FiniteMeasure ℝ) :
    init T μ =ᵐ[Clock.spaceTime T] fun p => HeatStart.evolve μ p.1 p.2 := by
  let V (z : ℝ × ℝ × ℝ) := if 0 < z.2.1 ∧ z.2.1 < (T:ℝ)
      then heatKernel z.2.1 (z.1-z.2.2) else 0
  have hm : Measurable V := by
    unfold V heatKernel
    have hs : Measurable (fun z : ℝ × ℝ × ℝ => z.2.1) := measurable_fst.comp measurable_snd
    refine Measurable.ite (hs (measurableSet_Ioo (a := (0:ℝ)) (b := (T:ℝ)))) ?_ measurable_const
    refine Measurable.ite (measurableSet_lt (measurable_const (a := (0:ℝ))) hs) ?_ measurable_const
    fun_prop
  have hv (y : ℝ) : (fun p => V (y,p)) =ᵐ[volume] atom T 0 y := by
    simpa only [V, NNReal.coe_zero,sub_zero] using (atom_ae T 0 y).symm
  have he := Parametric.integral_ae (atom_integrable T 0 μ) hm hv
  have hs : Clock.spaceTime T =
      (volume : Measure (ℝ × ℝ)).restrict (Ioo (0:ℝ) T ×ˢ univ) := by
    rw [Clock.spaceTime,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,Measure.volume_eq_prod ℝ ℝ,
      ← Measure.prod_restrict,Measure.restrict_univ]
  rw [hs]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ),
    ae_restrict_of_ae he] with p hp hep
  refine hep.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  unfold V
  rw [ite_eq_left (show 0 < p.1 ∧ p.1 < (T:ℝ) from hp.1),← neg_sub p.2 y,heatKernel_neg]

end Unified.Conv
