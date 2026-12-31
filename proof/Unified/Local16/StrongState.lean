import Unified.Local16.StrongOrder
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal ENNReal Topology CompactlySupported BoundedContinuousFunction
open SHEClosed.Conditional SHEUnified.R2B
namespace Unified.Local16.Strong
attribute [local instance] weak_borel weak_countable

/- The only auxiliary lifting of deterministic lemmas below is the
private Riesz limit argument from SHEClosed.Conditional.Representation.
It is used to identify the precise image of the finite-measure code. -/
section Riesz
variable {ι : Type*}
private theorem integral_dist_bound (μ : FiniteMeasure ℝ) {f g : C_c(ℝ, ℝ)}
    {ε : ℝ} (h : ∀ x, |f x - g x| ≤ ε) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ε * μ.toMeasure.real univ := by
  rw [dist_eq_norm, ← MeasureTheory.integral_sub f.integrable g.integrable]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => h x)

private theorem converge_tests {F : ι → C_c(ℝ, ℝ)} (hd : DenseTests F)
    (μ : ℕ → FiniteMeasure ℝ) {m : ℝ} {y : ι → ℝ}
    (hm : Tendsto (fun n => (μ n).toMeasure.real univ) atTop (𝓝 m))
    (hy : ∀ i, Tendsto (fun n => ∫ x, F i x ∂μ n) atTop (𝓝 (y i)))
    (g : C_c(ℝ, ℝ)) :
    ∃ a, Tendsto (fun n => ∫ x, g x ∂μ n) atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let B := |m| + 1
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨i,hi⟩ := hd g (ε / 4 / B) (by positivity)
  have hb : ∀ᶠ n in atTop, dist (∫ x, g x ∂μ n) (y i) < ε / 2 := by
    filter_upwards [hm.eventually (gt_mem_nhds (show m < B from
      (le_abs_self m).trans_lt (lt_add_one _))),
      (Metric.tendsto_nhds.mp (hy i)) (ε / 4) (by positivity)] with n hn hn'
    have he := (integral_dist_bound (μ n) hi).trans
      (mul_le_mul_of_nonneg_left hn.le (by positivity))
    rw [div_mul_cancel₀ _ hB.ne'] at he
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt he hn').trans_eq (by ring))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  refine ⟨N, fun k hk l hl => ?_⟩
  exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add (hN k hk) (hN l hl)).trans_eq
    (add_halves ε))

private theorem represent_limit {F : ι → C_c(ℝ, ℝ)} (hd : DenseTests F)
    (μ : ℕ → FiniteMeasure ℝ) {m : ℝ} {y : ι → ℝ}
    (hm : Tendsto (fun n => (μ n).toMeasure.real univ) atTop (𝓝 m))
    (hy : ∀ i, Tendsto (fun n => ∫ x, F i x ∂μ n) atTop (𝓝 (y i))) :
    ∃ ν : FiniteMeasure ℝ, ν.toMeasure.real univ ≤ m ∧
      ∀ i, (∫ x, F i x ∂ν) = y i := by
  choose L hL using converge_tests hd μ hm hy
  let Λ : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => by
        refine tendsto_nhds_unique (hL (f + g)) (((hL f).add (hL g)).congr ?_)
        exact fun n => (integral_add (μ := (μ n).toMeasure) f.integrable g.integrable).symm
      map_smul' := fun c f => by
        refine tendsto_nhds_unique (hL (c • f)) (((hL f).const_mul c).congr ?_)
        exact fun n => (integral_const_mul (μ := (μ n).toMeasure) c f).symm
      monotone' := fun f g h => le_of_tendsto_of_tendsto (hL f) (hL g)
        (Eventually.of_forall fun n => integral_mono f.integrable g.integrable h) }
  have hm0 : 0 ≤ m := ge_of_tendsto hm (Eventually.of_forall fun _ => measureReal_nonneg)
  have hu : RealRMK.rieszMeasure Λ univ ≤ ENNReal.ofReal m := by
    rw [isOpen_univ.measure_eq_iSup_isCompact]
    refine iSup_le fun K => iSup_le fun _ => iSup_le fun hK => ?_
    obtain ⟨f,hf,_,hc,hb⟩ := exists_continuous_one_zero_of_isCompact hK
      isClosed_empty (by simp)
    let g : C_c(ℝ, ℝ) := ⟨f,hc⟩
    refine (RealRMK.rieszMeasure_le_of_eq_one Λ (f := g) (fun x => (hb x).1)
      hK hf).trans (ENNReal.ofReal_le_ofReal ?_)
    apply le_of_tendsto_of_tendsto (hL g) hm
    filter_upwards with n
    have h := integral_mono (μ := (μ n).toMeasure) g.integrable (integrable_const (1 : ℝ))
      (fun x => (hb x).2)
    simpa using h
  have hfin := hu.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨RealRMK.rieszMeasure Λ, ⟨hfin⟩⟩, ?_, fun i => ?_⟩
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal hm0)
  · exact (RealRMK.integral_rieszMeasure Λ (F i)).trans (tendsto_nhds_unique (hL _) (hy i))

end Riesz

namespace Stamp

private theorem cutoffs (n : ℕ) : ∃ f : C_c(ℝ,ℝ),
    (∀ x, f x ∈ Icc (0:ℝ) 1) ∧ ∀ x : ℝ, |x| ≤ n → f x = 1 := by
  obtain ⟨f,hf,_,hc,hb⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_Icc (a := -(n : ℝ)) (b := n)) isClosed_empty (by simp)
  exact ⟨⟨f,hc⟩,hb,fun x hx => hf (abs_le.mp hx)⟩

abbrev Idx := ℕ ⊕ (ℕ × ℕ)
def test : Idx → C_c(ℝ,ℝ) := Sum.elim (fun n => (cutoffs n).choose) family

theorem dense : DenseTests test := by
  intro g ε hε
  obtain ⟨i,hi⟩ := dense_family g ε hε
  exact ⟨Sum.inr i,hi⟩

def record (μ : State) : ℝ × (Idx → ℝ) :=
  (μ.toMeasure.real univ,fun i => ∫ y, test i y ∂μ)

theorem record_inducing : Topology.IsInducing record := by
  have h : Continuous record := by
    have h1 : Continuous (fun μ : State => μ.toMeasure.real univ) := by
      simp_rw [← read_mass]
      exact (continuous_apply 0).comp read_continuous
    exact h1.prodMk (continuous_pi fun i =>
      FiniteMeasure.continuous_integral (test i).toBoundedContinuousFunction)
  apply Topology.isInducing_iff_nhds.mpr
  intro μ
  refine le_antisymm (tendsto_iff_comap.mp (h.tendsto μ)) ?_
  have ht : Tendsto id (comap record (𝓝 (record μ))) (𝓝 μ) :=
    dense.tendsto_weak (tendsto_comap (f:=record)).fst_nhds
      (tendsto_pi_nhds.mp (tendsto_comap (f:=record)).snd_nhds)
  exact tendsto_id'.mp ht

theorem read_limit (μ : State) :
    Tendsto (fun n => (record μ).2 (.inl n)) atTop (𝓝 (record μ).1) := by
  have ht : Tendsto (fun n => ∫ x, test (.inl n) x ∂μ) atTop (𝓝 (∫ _x : ℝ, (1:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (test (.inl n)).integrable.aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards with x
      have hx : test (.inl n) x ∈ Icc (0:ℝ) 1 := (cutoffs n).choose_spec.1 x
      rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
      exact hx.2
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)]
        with n hn using ((cutoffs n).choose_spec.2 x hn).symm
  simp only [integral_const,smul_eq_mul,mul_one] at ht
  exact ht

theorem record_range :
    range record = closure (range record) ∩
      ⋂ k : ℕ, ⋃ n : ℕ, {z : ℝ × (Idx → ℝ) | z.1 < z.2 (.inl n) + 1 / ((k:ℝ)+1)} := by
  ext z
  constructor
  · rintro ⟨μ,rfl⟩
    refine ⟨subset_closure (mem_range_self μ),mem_iInter.mpr fun k => ?_⟩
    have ht := (read_limit μ).add_const (1 / ((k:ℝ)+1))
    obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds
      (lt_add_of_pos_right _ (by positivity : 0 < 1 / ((k:ℝ)+1))))).exists
    exact mem_iUnion.mpr ⟨n,hn⟩
  · rintro ⟨hc,hk⟩
    obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp hc
    choose μ hμ using hp
    have ht' : Tendsto (fun n => record (μ n)) atTop (𝓝 z) :=
      ht.congr (fun n => (hμ n).symm)
    obtain ⟨ν,hle,hν⟩ := represent_limit dense μ (m:=z.1) (y:=z.2)
      ht'.fst_nhds (tendsto_pi_nhds.mp ht'.snd_nhds)
    have hmass : z.1 ≤ ν.toMeasure.real univ := by
      have hl : Tendsto (fun k : ℕ => ν.toMeasure.real univ + 1/((k:ℝ)+1))
          atTop (𝓝 (ν.toMeasure.real univ)) := by
        simpa using (tendsto_const_nhds (x:=ν.toMeasure.real univ)).add
          tendsto_one_div_add_atTop_nhds_zero_nat
      apply ge_of_tendsto hl
      filter_upwards with k
      obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp hk k)
      have h1 : z.2 (.inl n) ≤ ν.toMeasure.real univ := by
        rw [← hν]
        have h := integral_mono (μ:=ν.toMeasure) (test (.inl n)).integrable
          (integrable_const (1:ℝ)) (fun x => ((cutoffs n).choose_spec.1 x).2)
        simpa using h
      exact (show z.1 < _ from hn).le.trans (add_le_add h1 le_rfl)
    exact ⟨ν,Prod.ext (le_antisymm hle hmass) (funext hν)⟩

theorem state_polish : PolishSpace State := by
  have hh : IsGδ (range record) := by
    rw [record_range]
    exact isClosed_closure.isGδ.inter (IsGδ.iInter_of_isOpen fun k =>
      isOpen_iUnion fun n => isOpen_lt continuous_fst
        (((continuous_apply _).comp continuous_snd).add continuous_const))
  have := hh.polishSpace
  exact record_inducing.isEmbedding.toHomeomorph.isClosedEmbedding.polishSpace

end Stamp
end Unified.Local16.Strong
