import Unified.Local20.SingleStability
import Unified.Local20.CapPhysical
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The exact NNReal time axis and random real L² norm in the
Theory10 FieldLimit interface, without second moments in probability. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

variable {η : ℝ≥0} {B R δ : ℝ} {b : Ω → Field} {H V : ℝ≥0 → Ω → ℝ → ℝ}
    {κ : Type*} {d : HilbertBasis κ ℝ Conv.Space}
    {L N : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)

variable {c : ℝ≥0 → Ω → ℝ → ℝ} {W : Ω → Conv.Space}
variable {ξ : Ω → FiniteMeasure ℝ} {q : Ω → Field}
variable {γ : ℕ → Ω → WithTop ℝ≥0}

def vec (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (z : ℝ≥0 × ℝ) := H z.1 ω z.2

def gap (V H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :=
  lpNorm (vec V ω - vec H ω) 2 (Cap.box 1 univ)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem square_box (h : ∀ᵐ ω ∂P, MemLp (view H ω) 2 slab) :
    ∀ᵐ ω ∂P, MemLp (vec H ω) 2 (Cap.box 1 univ) := by
  filter_upwards [h] with ω hw
  rw [Cap.unit_slab,← Cap.map_box,Cap.embedding.memLp_map_measure_iff] at hw
  simp [Function.comp_def,view,Couple.Lip.slice,Cap.embed] at hw
  exact hw

omit m in
theorem gap_eq (V H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :
    gap V H ω = (eLpNorm (view (H-V) ω) 2 slab).toReal := by
  rw [Cap.unit_slab,← Cap.map_box,Cap.embedding.eLpNorm_map_measure]
  have he : view (H-V) ω ∘ Cap.embed = -(vec V ω - vec H ω) := by
    funext z
    simp [Cap.embed,view,Couple.Lip.slice,vec]
  rw [he,eLpNorm_neg]
  rfl

omit m in
theorem gap_stop {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : ((1:ℝ≥0) : WithTop ℝ≥0) ≤ τ ω) (V H : ℝ≥0 → Ω → ℝ → ℝ) :
    gap V H ω = (eLpNorm (view (stopField τ H - stopField τ V) ω) 2 slab).toReal := by
  rw [gap_eq]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [inside h] with y hy
  change view H ω y - view V ω y = view (stopField τ H) ω y - view (stopField τ V) ω y
  rw [stopped,stopped,ite_eq_left hy,ite_eq_left hy]

def missed (γ : ℕ → Ω → WithTop ℝ≥0) (n : ℕ) :=
  {ω | γ n ω < ((1:ℝ≥0) : WithTop ℝ≥0)}

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem missed_zero (hg : ∀ n, IsStoppingTime F (γ n)) (hc : Covers P γ) :
    Tendsto (fun n => P (missed γ n)) atTop (𝓝 0) := by
  have hm (n) : MeasurableSet (missed γ n) := F.le 1 _ ((hg n).measurableSet_lt 1)
  rw [← measure_empty (μ := P)]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ MeasurableSet.empty hm
  filter_upwards [hc] with ω hw
  filter_upwards [hw] with n hn
  exact iff_of_false (not_lt.mpr hn) (notMem_empty _)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem gap_markov {τ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime F τ)
    (p : PredictableField F H) (q : PredictableField F V) {x : ℝ} (hx : 0 < x) :
    P {ω | x ≤ ‖gap V H ω - (0 : Ω → ℝ) ω‖} ≤
      P {ω | τ ω < ((1:ℝ≥0) : WithTop ℝ≥0)} +
      energy P 0 (stopField τ H - stopField τ V) / (ENNReal.ofReal x)^2 := by
  let G := stopField τ H - stopField τ V
  have pg : PredictableField F G := Measurable.sub (p.stopField ht) (q.stopField ht)
  let A := fun ω => ∫⁻ y, ‖w 0 y * view G ω y‖ₑ ^ 2 ∂slab
  have ha : Measurable A := energy_meas 0 pg
  have hb := meas_ge_le_lintegral_div (μ := P) ha.aemeasurable
    (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hx).ne') (by finiteness)
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add le_rfl hb))
  intro ω hω
  by_cases hu : τ ω < ((1:ℝ≥0) : WithTop ℝ≥0)
  · exact Or.inl hu
  refine Or.inr ?_
  change x ≤ ‖gap V H ω - (0 : Ω → ℝ) ω‖ at hω
  rw [Pi.zero_apply,sub_zero,gap_stop (not_lt.mp hu),Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg] at hω
  change (ENNReal.ofReal x)^2 ≤ A ω
  simp only [A,w,neg_zero,zero_mul,Real.exp_zero,one_mul]
  rw [← sq_norm (density_meas pg ω).aestronglyMeasurable]
  exact pow_le_pow_left ((ENNReal.ofReal_le_ofReal hω).trans ENNReal.ofReal_toReal_le) _
omit [F.IsRightContinuous] [F.IsComplete P] in
theorem in_probability (hg : ∀ n, IsStoppingTime F (γ n)) (hc : Covers P γ)
    {U : ℕ → ℝ≥0 → Ω → ℝ → ℝ} (p : PredictableField F H)
    (q : ∀ i, PredictableField F (U i))
    (ht : ∀ n, Tendsto (fun i => energy P 0
      (stopField (γ n) H - stopField (γ n) (U i))) atTop (𝓝 0)) :
    TendstoInMeasure P (fun i => gap (U i) H) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro x hx
  refine tendsto_order.mpr ⟨fun y hy => (not_lt_of_ge bot_le hy).elim,?_⟩
  intro y hy
  obtain ⟨n,hn⟩ := ((missed_zero hg hc).eventually (gt_mem_nhds hy)).exists
  have hd := ENNReal.Tendsto.mul_const (ht n)
    (Or.inr (ENNReal.inv_ne_top.mpr (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hx).ne')))
  have hb := (tendsto_const_nhds (x := P (missed γ n))).add hd
  rw [zero_mul,add_zero] at hb
  filter_upwards [hb.eventually (gt_mem_nhds hn)] with i hi
  refine lt_of_le_of_lt (gap_markov (hg n) p (q i) hx) ?_
  rw [div_eq_mul_inv]
  exact hi

def FieldLimit (F : Filtration ℝ≥0 m) (P : Measure Ω)
    (U : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) :=
  (∀ i, PredictableField F (U i)) ∧ PredictableField F H ∧
    (∀ i, ∀ᵐ ω ∂P, MemLp (vec (U i) ω) 2 (Cap.box 1 univ)) ∧
    (∀ᵐ ω ∂P, MemLp (vec H ω) 2 (Cap.box 1 univ)) ∧
    TendstoInMeasure P (fun i => gap (U i) H) atTop 0

include e in
theorem field_limit [Countable κ] (d : HilbertBasis κ ℝ Conv.Space) (D : MarkedPRM a P F)
    (hm : 0 < M) (hB : 0 ≤ B) (hR : 0 ≤ R) (hb : Coefficient P B (view c))
    (hr : Supported P R (view c)) (pc : PredictableField F c)
    (hξ : Measurable[F 0] ξ) (hq : Cap.Density P F q) :
    ∃ H L, ∃ U : ℝ → ℝ≥0 → Ω → ℝ → ℝ, ∃ J : ℝ → ℝ≥0 → Ω → Conv.Space,
      Solution d D M (Ioc 0 M) c (Cap.data ξ q) H L ∧ Positive P (view H) ∧
      (∀ ε, 0 < ε → ε < M → Solution d D M (Ioc ε M) c (Cap.data ξ q) (U ε) (J ε) ∧
        Positive P (view (U ε))) ∧
      ∀ ε : ℕ → ℝ, (∀ i, 0 < ε i) → (∀ i, ε i < M) → Tendsto ε atTop (𝓝 0) →
        FieldLimit F P (fun i => U (ε i)) H := by
  obtain ⟨H,L,U,J,h,hp,hu,hc,hg,ht⟩ := unstop e d D hm hB hR hb hr pc hξ hq
  refine ⟨H,L,U,J,h,hp,hu,?_⟩
  intro ε he hl hx
  have hi (i) := (hu (ε i) (he i) (hl i)).1
  have hn : Tendsto ε atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx,Eventually.of_forall he⟩
  exact ⟨fun i => (hi i).pred,h.pred,fun i => square_box (hi i).mem,square_box h.mem,
    in_probability hg hc h.pred (fun i => (hi i).pred) (fun n => (ht n).comp hn)⟩

end Unified.Local20.Single
