import Unified.BridgeFiniteBase
import Unified.PoissonLocalization

/-! Extension of the predictable count identity to bounded predictable fields.
The deterministic simple approximants converge in the intensity L² space
and pointwise on every section. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.Stable.MarkedPRM

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) (A : Window a)
    {g k : Ω × Point → ℝ}

namespace Bridge

def Realizes (g : Ω × Point → ℝ) : Prop :=
  (∀ ω, ∀ N : Measure Point, N A.carrier ≠ ∞ → Integrable (fun q ↦ g (ω,q)) N) ∧
  ∃ v : (elementary a P F).topologicalClosure,
    (v.val : Ω × Point → ℝ) =ᵐ[P.prod (intensity a)] g ∧
    (D.integralL2 v : Ω → ℝ) =ᵐ[P] fun ω ↦
      (∫ q, g (ω,q) ∂D.N ω) - ∫ q, g (ω,q) ∂intensity a

theorem realizes_zero : Realizes D A 0 := by
  refine ⟨fun _ _ _ ↦ integrable_zero _ _ _, 0, Lp.coeFn_zero ℝ _ _, ?_⟩
  rw [map_zero]
  exact (Lp.coeFn_zero ℝ 2 P).trans (ae_of_all _ fun _ ↦ by simp)

theorem Realizes.add {D : MarkedPRM a P F} {A : Window a} (hg : Realizes D A g)
    (hk : Realizes D A k) : Realizes D A (g + k) := by
  obtain ⟨ig,u,hu,hu'⟩ := hg
  obtain ⟨ik,v,hv,hv'⟩ := hk
  refine ⟨fun ω N hn ↦ (ig ω N hn).add (ik ω N hn), u+v,
    (Lp.coeFn_add u.val v.val).trans (hu.add hv),?_⟩
  rw [map_add]
  filter_upwards [Lp.coeFn_add (D.integralL2 u) (D.integralL2 v), hu', hv', CountProof.N_fin D A]
    with ω hω h1 h2 hn
  simp only [hω, Pi.add_apply, h1,h2,integral_add (ig ω _ hn) (ik ω _ hn),
    integral_add (ig ω _ A.finite) (ik ω _ A.finite)]
  ring

theorem realizes_term {E : Set (Ω × Point)} (hE : E ⊆ univ ×ˢ A.carrier)
    (h : MarkedPredictable F (E.indicator (fun _ ↦ (1 : ℝ)))) (c : ℝ) :
    Realizes D A (E.indicator (fun _ ↦ c)) := by
  obtain ⟨me,_,u,hu,hu'⟩ := CountProof.represent D A hE h
  have hm (ω : Ω) := me.preimage (measurable_const.prodMk measurable_id : Measurable (Prod.mk ω))
  refine ⟨fun ω N hn ↦ ?_, c • u, ?_, ?_⟩
  · change Integrable ((Prod.mk ω ⁻¹' E).indicator (fun _ ↦ c)) N
    exact (integrable_indicator_iff (hm ω)).mpr (integrableOn_const (CountProof.section_fin A hE ω hn))
  · refine (Lp.coeFn_smul c u.val).trans ?_
    filter_upwards [hu] with p hp
    by_cases hx : p ∈ E <;> simp [hp,hx]
  · rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (D.integralL2 u),hu'] with ω hω h1
    have he (μ : Measure Point) : (∫ q, E.indicator (fun _ ↦ c) (ω,q) ∂μ) =
        μ.real (Prod.mk ω ⁻¹' E) * c :=
      integral_indicator_const c (hm ω)
    rw [hω, Pi.smul_apply,h1,smul_eq_mul, he,he,CountProof.centeredSection]
    ring

theorem realizes_simple (u : SimpleFunc (Ω × Point) ℝ) (h : MarkedPredictable F u)
    (hS : ∀ z, z.2 ∉ A.carrier → u z = 0) : Realizes D A u := by
  classical
  let term := fun c : ℝ ↦ {z | u z = c}.indicator (fun _ ↦ c)
  have ht (c : ℝ) : Realizes D A (term c) := by
    by_cases hc : c = 0
    · subst c
      have he : term 0 = 0 := by funext z; simp [term]
      rw [he]; exact realizes_zero D A
    have hs : {z | u z = c} ⊆ univ ×ˢ A.carrier :=
      fun z hz ↦ ⟨mem_univ _, by_contra fun hn ↦ hc ((show u z = c from hz).symm.trans (hS z hn))⟩
    apply realizes_term D A hs
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    change Measurable ({p : (ℝ≥0 × Ω) × ℝ × ℝ | u (p.1.2,p.1.1,p.2) = c}.indicator (fun _ ↦ (1:ℝ)))
    exact measurable_const.indicator (measurableSet_eq_fun h measurable_const)
  have hall (s : Finset ℝ) : Realizes D A (∑ c ∈ s, term c) := by
    induction s using Finset.induction_on with
    | empty => simpa using realizes_zero D A
    | @insert c s hc ih => rw [Finset.sum_insert hc]; exact (ht c).add ih
  have he : (∑ c ∈ u.range, term c) = (u : Ω × Point → ℝ) := by
    funext z
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (u z) (u.mem_range_self z)]
    · simp [term]
    · intro c _ hc
      simp [term, Ne.symm hc]
  exact he ▸ hall u.range

end Bridge

variable (h : MarkedPredictable F g) {B : ℝ} (hB : ∀ z, ‖g z‖ ≤ B)
    (hS : ∀ z, z.2 ∉ A.carrier → g z = 0)
    (hf : MemLp g 2 (P.prod (intensity a)))

include hB hS in
theorem integral_finite :
    (D.predictableIntegral h hf : Ω → ℝ) =ᵐ[P] fun ω ↦
      (∫ q, g (ω,q) ∂D.N ω) - ∫ q, g (ω,q) ∂intensity a := by
  let S := range g ∪ {0}
  have h0 : (0 : ℝ) ∈ S := Or.inr rfl
  let u := SimpleFunc.approxOn g h.measurable S 0 h0
  have hnorm (z) (n) : ‖u n z‖ ≤ ‖g z‖ + ‖g z‖ :=
    SimpleFunc.norm_approxOn_zero_le h.measurable h0 z n
  have hp (n : ℕ) : MarkedPredictable F (u n) := by
    have he : u n = (SimpleFunc.approxOn id measurable_id S 0 h0 n).comp g h.measurable :=
      SimpleFunc.approxOn_comp measurable_id h.measurable h0 n
    rw [he, SimpleFunc.coe_comp]
    exact (SimpleFunc.measurable _).comp h
  have hsu (n) (z) (hz : z.2 ∉ A.carrier) : u n z = 0 :=
    norm_le_zero_iff.mp (by simpa [hS z hz] using hnorm z n)
  choose v hv hv' using fun n ↦ (Bridge.realizes_simple D A (u n) (hp n) (hsu n)).2
  let x : (elementary a P F).topologicalClosure := ⟨hf.toLp _, h.mem_closure hf⟩
  have ht : Tendsto v atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply (SimpleFunc.tendsto_approxOn_range_Lp (by norm_num : (2:ℝ≥0∞) ≠ ∞)
      h.measurable hf).congr
    intro n
    exact Lp.ext ((SimpleFunc.memLp_approxOn_range h.measurable hf n).coeFn_toLp.trans (hv n).symm)
  obtain ⟨k,hk,hl⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((D.integralL2.continuous.tendsto x).comp ht)).exists_seq_tendsto_ae
  filter_upwards [hl,ae_all_iff.mpr hv', CountProof.N_fin D A] with ω hω he hn
  have hs (N : Measure Point) (hN : N A.carrier ≠ ∞) :
      Tendsto (fun n ↦ ∫ q, u n (ω,q) ∂N) atTop (𝓝 (∫ q, g (ω,q) ∂N)) := by
    have hi := (finite_section A h hB hS ω hN).norm
    refine tendsto_integral_of_dominated_convergence (fun q ↦ ‖g (ω,q)‖ + ‖g (ω,q)‖)
      (fun n ↦ ((Bridge.realizes_simple D A (u n) (hp n) (hsu n)).1 ω N hN).aestronglyMeasurable)
      (hi.add hi) (fun n ↦ ae_of_all _ fun q ↦ hnorm _ n) ?_
    filter_upwards with q
    exact SimpleFunc.tendsto_approxOn h.measurable h0 (subset_closure (Or.inl (mem_range_self _)))
  exact tendsto_nhds_unique hω ((((hs _ hn).sub (hs _ A.finite)).comp hk.tendsto_atTop).congr
    (fun i ↦ (he (k i)).symm))

include hB hS in
theorem process_raw (t : ℝ≥0) :
    D.process h hf t =ᵐ[P] fun ω ↦ raw a (D.N ω) (fun q ↦ g (ω,q)) t := by
  let E := {z : Ω × Point | z.2.1 ≤ t}
  let k := E.indicator g
  have hp : MarkedPredictable F k := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun p : ℝ≥0 × Ω ↦ p.1) := by
      apply measurable_of_Ioi
      intro s
      convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ using 1
      ext p
      simp
    change Measurable ({p : (ℝ≥0 × Ω) × ℝ × ℝ | p.1.1 ≤ t}.indicator
      (fun p ↦ g (p.1.2,p.1.1,p.2)))
    exact Measurable.indicator h (measurableSet_le (ht.comp measurable_fst) measurable_const)
  have hk (z) : ‖k z‖ ≤ B := by
    by_cases hz : z ∈ E
    · simpa [k,hz] using hB z
    · simpa [k,hz] using (norm_nonneg _).trans (hB z)
  have hks (z) (hz : z.2 ∉ A.carrier) : k z = 0 := by simp [k,indicator,hS z hz]
  have hkf := finite_memLp (P := P) A hp hk hks
  refine (D.process_ae h hf t).trans ?_
  have he : stopped (fun _ : Ω ↦ (t : WithTop ℝ≥0)) g =ᵐ[P.prod (intensity a)] k := by
    filter_upwards [positive_time_ae P a] with z hz
    have hm : z ∈ untilSet (fun _ : Ω ↦ (t : WithTop ℝ≥0)) ↔ z ∈ E :=
      ⟨fun h ↦ WithTop.coe_le_coe.mp h.2, fun h ↦ ⟨hz,WithTop.coe_le_coe.mpr h⟩⟩
    by_cases he : z ∈ E
    · exact (indicator_of_mem (hm.mpr he) g).trans (indicator_of_mem he g).symm
    · exact (indicator_of_notMem (mt hm.mp he) g).trans (indicator_of_notMem he g).symm
  rw [D.integral_congr _ _ hp hkf he]
  refine (D.integral_finite A hp hk hks hkf).trans (ae_of_all _ fun ω ↦ ?_)
  have hm : MeasurableSet {q : Point | q.1 ≤ t} := measurableSet_le measurable_fst measurable_const
  have heq (N : Measure Point) : (∫ q, k (ω,q) ∂N) = ∫ q in {q : Point | q.1 ≤ t}, g (ω,q) ∂N :=
    integral_indicator hm
  exact congrArg₂ (· - ·) (heq (D.N ω)) (heq (intensity a))

end Unified.Stable.MarkedPRM
