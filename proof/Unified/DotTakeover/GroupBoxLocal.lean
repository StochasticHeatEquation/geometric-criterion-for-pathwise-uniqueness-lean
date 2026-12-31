import Unified.DotTakeover.GroupBoxUniform
import Actual.PathMeas
import Actual.Polish

/- Model L¹loc by compatible restrictions to [-n,n], with the
   subspace topology of the countable product of L¹ spaces. The
   closed-range proof uses the argument of Actual.Polish. -/
open MeasureTheory Set Filter TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.BoxTight

def interval (n : ℕ) : Set ℝ := Icc (-(n:ℝ)) n
abbrev measure (n : ℕ) := (volume : Measure ℝ).restrict (interval n)
abbrev Block (n : ℕ) := Lp ℝ 1 (measure n)
abbrev Blocks := ∀ n : ℕ, Block n
abbrev consistent : Set Blocks :=
  {v | ∃ g : ℝ → ℝ, ∀ n, (v n : ℝ → ℝ) =ᵐ[measure n] g}

def LocalL1 := {v : Blocks // v ∈ consistent}

instance localTopology : TopologicalSpace LocalL1 :=
  inferInstanceAs (TopologicalSpace {v : Blocks // v ∈ consistent})
instance localMeasurable : MeasurableSpace LocalL1 := borel LocalL1
instance localBorel : BorelSpace LocalL1 := ⟨rfl⟩

theorem mem_interval {x : ℝ} {n : ℕ} : x ∈ interval n ↔ |x| ≤ n := abs_le.symm

theorem interval_subset {n N : ℕ} (hn : n ≤ N) : interval n ⊆ interval N :=
  fun _ hx => mem_interval.mpr ((mem_interval.mp hx).trans (by exact_mod_cast hn))

theorem interval_compact (n : ℕ) : IsCompact (interval n) := isCompact_Icc

instance measureFinite (n : ℕ) : IsFiniteMeasure (measure n) :=
  isFiniteMeasure_restrict.mpr (interval_compact n).measure_lt_top.ne

theorem consistent_closed : IsClosed consistent := by
  apply IsSeqClosed.isClosed
  intro w v hw ht
  choose g hg using hw
  have h (n : ℕ) : TendstoInMeasure (measure n) g atTop (fun x => v n x) := by
    refine TendstoInMeasure.congr (fun i => hg i n) EventuallyEq.rfl
      (tendstoInMeasure_of_tendsto_Lp (tendsto_pi_nhds.mp ht n))
  refine ⟨fun x => v ⌈|x|⌉₊ x,fun N => ?_⟩
  have same (n : ℕ) : ∀ᵐ x ∂volume, n ≤ N → x ∈ interval n → v n x = v N x := by
    by_cases hn : n ≤ N
    · have hs : measure n ≤ measure N := Measure.restrict_mono (interval_subset hn) le_rfl
      have h' : TendstoInMeasure (measure n) g atTop (fun x => v N x) := by
        intro ε hε
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h N ε hε)
          (fun _ => zero_le) (fun _ => hs _)
      have he := tendstoInMeasure_ae_unique (h n) h'
      filter_upwards [(ae_restrict_iff' (show MeasurableSet (interval n) from
        measurableSet_Icc)).mp he] with x hx _ hx' using hx hx'
    exact ae_of_all _ fun _ hh => (hn hh).elim
  filter_upwards [ae_restrict_mem (show MeasurableSet (interval N) from measurableSet_Icc),
    ae_restrict_of_ae (ae_all_iff.mpr same)] with x hx he
  exact (he ⌈|x|⌉₊ (Nat.ceil_le.mpr (mem_interval.mp hx))
    (mem_interval.mpr (Nat.le_ceil _))).symm

def pack (g : ℝ → ℝ) : LocalL1 := by
  classical
  exact if h : ∀ n, MemLp g 1 (measure n) then
    ⟨fun n => (h n).toLp g,g,fun n => (h n).coeFn_toLp⟩
  else ⟨0,0,fun n => Lp.coeFn_zero _ _ _⟩

theorem pack_ae {g : ℝ → ℝ} (hi : Integrable g) (n : ℕ) :
    ((pack g).val n : ℝ → ℝ) =ᵐ[measure n] g := by
  classical
  have h (i : ℕ) : MemLp g 1 (measure i) := memLp_one_iff_integrable.mpr hi.integrableOn
  unfold pack
  erw [dif_pos h]
  exact (h n).coeFn_toLp

/-- Each compact interval is contained in an integer window. -/
theorem local_convergence {K : Set ℝ} (hk : IsCompact K) {u : ℕ → LocalL1} {v : LocalL1}
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ j n, ((u j).val n : ℝ → ℝ) =ᵐ[measure n] f j)
    (hg : ∀ n, (v.val n : ℝ → ℝ) =ᵐ[measure n] g)
    (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => eLpNorm (f j - g) 1 (volume.restrict K)) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := hk.isBounded.exists_norm_le
  obtain ⟨n,hn⟩ := exists_nat_ge R
  have hs : K ⊆ interval n := by
    intro x hx
    exact mem_interval.mpr (by simpa only [Real.norm_eq_abs] using (hR x hx).trans hn)
  have hc : Continuous (fun z : LocalL1 => z.val n) :=
    (continuous_apply n).comp (show Continuous (fun z : LocalL1 => (z.val : Blocks)) from
      (show Topology.IsInducing (fun z : LocalL1 => (z.val : Blocks)) from ⟨rfl⟩).continuous)
  have hl : Tendsto (fun j => ‖(u j).val n - v.val n‖ₑ) atTop (𝓝 0) := by
    simpa using (((hc.tendsto v).comp h).sub (tendsto_const_nhds (x := v.val n))).eNorm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => zero_le) fun j => ?_
  change eLpNorm (f j - g) 1 (volume.restrict K) ≤ ‖(u j).val n - v.val n‖ₑ
  rw [Lp.eNorm_def,eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((hf j n).sub (hg n)))]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {f : Ω → ℝ → ℝ}

include F in
theorem block_meas [F.IsComplete P] (n : ℕ)
    [MeasurableSpace (Block n)] [BorelSpace (Block n)] [SecondCountableTopology (Block n)]
    (hm : Measurable (Function.uncurry f)) (hi : ∀ᵐ w ∂P, Integrable (f w)) :
    Measurable (fun w => (pack (f w)).val n) := by
  apply PathSpace.dist_meas
  intro y
  have hd : Measurable (fun p : Ω × ℝ => f p.1 p.2 - y p.2) :=
    hm.sub ((Lp.stronglyMeasurable y).measurable.comp measurable_snd)
  refine PathSpace.meas_ae (P:=P) (F:=F)
    (hd.eNorm.lintegral_prod_right' (ν := measure n)) ?_
  filter_upwards [hi] with w hw
  rw [Lp.edist_def,eLpNorm_congr_ae ((pack_ae hw n).sub (EventuallyEq.rfl (f:=(y:ℝ → ℝ))))]
  exact eLpNorm_one_eq_lintegral_eNorm
    (hd.comp (f := fun x => (w,x)) (measurable_const.prodMk measurable_id)).aestronglyMeasurable

include F in
theorem pack_meas [F.IsComplete P]
    (hm : Measurable (Function.uncurry f)) (hi : ∀ᵐ w ∂P, Integrable (f w)) :
    Measurable (fun w => pack (f w)) := by
  let (n : ℕ) : MeasurableSpace (Block n) := borel _
  have (n : ℕ) : BorelSpace (Block n) := ⟨rfl⟩
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have (n : ℕ) : MeasureTheory.IsSeparable (measure n) := by unfold measure; infer_instance
  have (n : ℕ) : SecondCountableTopology (Block n) := Lp.SecondCountableTopology
  have h : Measurable (fun w => (pack (f w)).val) :=
    Measurable.of_eval fun n => block_meas (F:=F) n hm hi
  have he : Topology.IsInducing (fun z : LocalL1 => (z.val : Blocks)) := ⟨rfl⟩
  apply measurable_of_isOpen
  intro U hU
  obtain ⟨s,hs,rfl⟩ := he.isOpen_iff.mp hU
  exact h hs.measurableSet

end SHEClosed.Actual.BoxTight
#print axioms SHEClosed.Actual.BoxTight.consistent_closed
#print axioms SHEClosed.Actual.BoxTight.local_convergence
#print axioms SHEClosed.Actual.BoxTight.pack_meas
