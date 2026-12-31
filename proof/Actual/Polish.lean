import Actual.FromLaw
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace
open Limit


abbrev consistent : Set ProductLp := {e | ∃ g : Sample, ∃ h : Valid g, embed h = e}

def stitch (e : ProductLp) (s : ℝ≥0) (x : ℝ) : ℝ≥0 :=
  ((e ⌈(s:ℝ)⌉₊).1 (s,x)).toNNReal

theorem stitch_borel (e : ProductLp) : Measurable fun z : Plane => stitch e z.1.toNNReal z.2 := by
  have hu : Measurable fun p : ℕ × Plane => (e p.1).1 p.2 :=
    measurable_from_prod_countable_right fun n => (Lp.stronglyMeasurable (e n).1).measurable
  have ht : Measurable (fun z : Plane => (z.1.toNNReal:ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_real_toNNReal.comp measurable_fst)
  exact (hu.comp (ht.nat_ceil.prodMk (ht.prodMk measurable_snd))).real_toNNReal

theorem read_nonneg {f : ℕ → Plane → ℝ} {g : Plane → ℝ} {ν : Measure Plane}
    (h : TendstoInMeasure ν f atTop g) (hf : ∀ n z, 0 ≤ f n z) :
    ∀ᵐ z ∂ν, 0 ≤ g z := by
  obtain ⟨k,_,hk⟩ := h.exists_seq_tendsto_ae
  exact hk.mono fun z hz => ge_of_tendsto' hz (fun i => hf _ _)

theorem restrict_strip {f : ℕ → Plane → ℝ} {g : Plane → ℝ} {n N : ℕ}
    (h : TendstoInMeasure (Clock.spaceTime N) f atTop g) (hle : n ≤ N) :
    TendstoInMeasure (Clock.spaceTime n) f atTop g := by
  intro ε hε
  have hh : Clock.spaceTime n ≤ Clock.spaceTime N := by
    exact sub_strip (show ((n:ℝ≥0):ℝ) ≤ (N:ℝ) by simpa using hle)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => zero_le) fun i => hh _

theorem lift_eq {n N : ℕ} {f g : Plane → ℝ}
    (h : f =ᵐ[Clock.spaceTime n] g) :
    ∀ᵐ z ∂Clock.spaceTime N, n ≤ N → z.1 ≤ (n:ℝ) → f z = g z := by
  rw [on_strip] at h ⊢
  apply (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mpr
  filter_upwards [(ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mp h] with z hz ht _ hs
  exact hz ⟨⟨ht.1.1,by simpa using hs⟩,mem_univ _⟩

theorem stitched {f : ℕ → Plane → ℝ} {e : ProductLp}
    (h : ∀ n : ℕ, TendstoInMeasure (Clock.spaceTime n) f atTop (fun z => (e n).1 z))
    (hf : ∀ n z, 0 ≤ f n z) (N : ℕ) :
    value (stitch e) =ᵐ[Clock.spaceTime N] (fun z => (e N).1 z) := by
  have hu (n : ℕ) : ∀ᵐ z ∂Clock.spaceTime N, n ≤ N → z.1 ≤ (n:ℝ) → (e n).1 z = (e N).1 z := by
    by_cases hn : n ≤ N
    · have he := tendstoInMeasure_ae_unique (h n) (restrict_strip (h N) hn)
      exact lift_eq he
    exact ae_of_all _ fun _ h' => (hn h').elim
  have ht : ∀ᵐ z ∂Clock.spaceTime N, z.1 ∈ Ioc 0 ((N:ℝ≥0):ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ae_all_iff.mpr hu,ht,read_nonneg (h N) hf] with z hz ht' hn
  rw [value,stitch,Real.coe_toNNReal _ ht'.1.le,Prod.mk.eta,hz ⌈z.1⌉₊
    (Nat.ceil_le.mpr (by simpa using ht'.2)) (Nat.le_ceil _),Real.coe_toNNReal _ hn]

theorem consistent_closed : IsClosed consistent := by
  apply IsSeqClosed.isClosed
  intro w e hw ht
  choose g hg hge using hw
  let f := fun n => value (g n)
  have h1 (n : ℕ) : TendstoInMeasure (Clock.spaceTime n) f atTop (fun z => (e n).1 z) := by
    refine TendstoInMeasure.congr (fun i => ?_) (EventuallyEq.rfl)
      (tendstoInMeasure_of_tendsto_Lp (tendsto_pi_nhds.mp ht n).fst_nhds)
    rw [← hge i]
    exact ((hg i).one n).coeFn_toLp
  have h2 (n : ℕ) : TendstoInMeasure (Clock.spaceTime n) f atTop (fun z => (e n).2 z) := by
    refine TendstoInMeasure.congr (fun i => ?_) (EventuallyEq.rfl)
      (tendstoInMeasure_of_tendsto_Lp (tendsto_pi_nhds.mp ht n).snd_nhds)
    rw [← hge i]
    exact ((hg i).two n).coeFn_toLp
  have he := stitched h1 (fun _ _ => NNReal.coe_nonneg _)
  have he' := fun n => (he n).trans (tendstoInMeasure_ae_unique (h1 n) (h2 n))
  have hv : Valid (stitch e) :=
    ⟨stitch_borel _,fun n => (memLp_congr_ae (he n)).mpr (Lp.memLp _),
      fun n => (memLp_congr_ae (he' n)).mpr (Lp.memLp _)⟩
  refine ⟨_,hv,?_⟩
  funext n
  exact Prod.ext (Lp.ext (((hv.one n).coeFn_toLp).trans (he n)))
    (Lp.ext (((hv.two n).coeFn_toLp).trans (he' n)))

instance spacePolish : PolishSpace Space := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have (n : ℕ) : MeasureTheory.IsSeparable (Clock.spaceTime n) := by unfold Clock.spaceTime; infer_instance
  have (n : ℕ) : SecondCountableTopology (Lp ℝ 1 (Clock.spaceTime n)) := Lp.SecondCountableTopology
  have (n : ℕ) : SecondCountableTopology (Lp ℝ 2 (Clock.spaceTime n)) := Lp.SecondCountableTopology
  have : PolishSpace ProductLp := by unfold ProductLp; infer_instance
  exact consistent_closed.polishSpace

end SHEClosed.Actual.PathSpace
