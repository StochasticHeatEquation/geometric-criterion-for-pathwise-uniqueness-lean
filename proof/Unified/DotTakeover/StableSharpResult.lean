import Unified.DotTakeover.StableKernelLimit
import Unified.DotTakeover.StableHeatResult
noncomputable section
open scoped ContDiff
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial Unified.Stable
open scoped NNReal ENNReal
namespace Unified.DotTakeover.StableSharpResult
open Unified.Theory09 Unified.NG Unified.NGL Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform StableCylinder StableKernelLimit StableGrowth
open Unified.Stable.Laplace
open _root_.Theory05.Walsh.Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {γ : ℝ} [F.IsRightContinuous] [F.IsComplete P]

set_option maxHeartbeats 1400000 in
theorem result_limit (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) {c : ℝ} (hc : 0 < c) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4)
    {R : ℕ → ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ} (ht : Approx R K)
    {q : ℕ → ℝ} {s : ℝ} (hlim : Tendsto q atTop (𝓝 s))
    (hr : ∀ j, StableHeatResult.Result P μ X u a γ (shapeStop X u A (a.val*γ) n T t) T (Bsharp x₀ β p)
      i c h k x (R j) (q j)) :
    StableHeatResult.Result P μ X u a γ (shapeStop X u A (a.val*γ) n T t) T (Bsharp x₀ β p) i c h k x K s := by
  let σ := shapeStop X u A (a.val*γ) n T t
  let ν := stopped P σ
  let B := Bsharp x₀ β p
  let V := fun U => shapeValue B i c h k x U
  let H := fun U v => baseHeat B i c h k x U (preState X v)
  let J := fun U => markBill (fun _ => intensity a) (endTime σ T) (physicalMark (V U) X γ u)
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths hA _ n T t
  have : IsFiniteMeasure ν := stopped_finite hσ (t := t) (fun _ => min_le_left ..)
  have hh' := hA.trans_le hh
  obtain ⟨d,hd,hl⟩ := weight_floor hA hh x k hn
  have hstate := stopped_state S.paths hA (a.val*γ) n T t
  have hb (j) (y z) : |R j y z| ≤ 1 := by simpa only [Real.norm_eq_abs] using (ht.good j).2 y z
  have hKb (y z) : |K y z| ≤ 1 := by simpa only [Real.norm_eq_abs] using ht.limit.2 y z
  obtain ⟨_,_,_,M,hM,hB⟩ := Bsharp_regular hx hβ p
  have hy := stable_terminal_kernel_limit S A hA n T t hh c k x hM (fun z hz => (hB z hz).1) i
    (fun j => (ht.good j).1) ht.limit.1 hb hKb ht.pt (fun j => (hr j).1)
  obtain ⟨C,hC⟩ := heat_bound hx hβ p hc hh' k x n hd i
  have hH := strong_dct (P := ν) (U := fun j => H (R j)) (V := H K)
    (fun j => (hr j).2.1) (integrable_const C) (hstate.mono fun v h j =>
      hC _ (ht.good j) _ h.1 (hl _ h.2)) (Eventually.of_forall fun v =>
        ht.heat hh' c k x B i (preState X v))
  obtain ⟨hJp,hJ,hJlim⟩ := stable_mark_kernel_limit S A hA hn T t hh c k x hx hβ p i
    (fun j => (ht.good j).1) ht.limit.1 hb hKb ht.pt (fun j => (hr j).2.2.2.1) (fun j => (hr j).2.2.1)
  exact ⟨hy.1,hH.1,hJ,hJp,tendsto_nhds_unique (hy.2.sub (ht.v hh' c k x B i μ))
    (((hH.2.add (hlim.const_mul (flag i))).add hJlim).congr fun j => (hr j).2.2.2.2.symm)⟩

theorem coeff_bound (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) :
    let C := coeff u (Bsharp x₀ β p) h k x
    Measurable C ∧ ∃ M, ∀ᵐ v ∂stopped P (shapeStop X u A (a.val*γ) n T t), ‖C v‖ ≤ M := by
  intro C
  have hz := weightedMass_measurable S.paths.predictable (weight_measurable (hA.trans_le hh) k x)
  obtain ⟨_,hm,_,M,hM,hb⟩ := Bsharp_regular hx hβ p
  obtain ⟨d,_,hd,_,hw⟩ := stopped_window S.paths hA hh (a.val*γ) |x| k hn T t
  refine ⟨(hm.comp hz).div hz,M/d,?_⟩
  filter_upwards [hw] with v hv
  have hz' := (hv h ⟨hh,le_rfl⟩ x le_rfl).1.1
  have hp := hd.trans_le hz'
  unfold C coeff
  dsimp only
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (hb _ hp).1 hp.le).trans
    (div_le_div_of_nonneg_left hM hd hz')

theorem slot_integrable (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    (n : ℕ) (T t : ℝ≥0) {K : ℝ → ℝ → ℝ} (hk : SmoothSum K) :
    Integrable (fun v => heatSlot K (preState X v)) (stopped P (shapeStop X u A (a.val*γ) n T t)) := by
  have h := hk.slot_smooth
  obtain ⟨C,hC⟩ := h.bounded
  have hi := (stopped_kernel_any S.paths hA (a.val*γ) n T t
    (show boundedKernel (slot K) C from ⟨h.cont.measurable,hC⟩)).1
  exact hi.const_mul (1/2:ℝ)

theorem fixed_smoothing (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) {c : ℝ} (hc : 0 < c) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4)
    {R : ℕ → ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ} (ht : Approx R K)
    (hs : ∀ j, SmoothSum (R j))
    (h₁ : TendstoUniformly (fun j (v : ℝ × ℝ) => slot (weightedKernel h k x (R j)) v.1 v.2)
      (fun v => slot (weightedKernel h k x K) v.1 v.2) atTop)
    (h₂ : TendstoUniformly (fun j (v : ℝ × ℝ) =>
      slot (transposeK (weightedKernel h k x (R j))) v.1 v.2)
      (fun v => slot (transposeK (weightedKernel h k x K)) v.1 v.2) atTop) :
    let σ := shapeStop X u A (a.val*γ) n T t
    let B := Bsharp x₀ β p
    StableHeatResult.Result P μ X u a γ σ T B i c h k x K (∫ v, slotTerm X u B h k x K v ∂stopped P σ) := by
  intro σ B
  let ν := stopped P σ
  let C := coeff u B h k x
  let U := fun j => weightedKernel h k x (R j)
  let V := weightedKernel h k x K
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths hA _ n T t
  have : IsFiniteMeasure ν := stopped_finite hσ (t := t) (fun _ => min_le_left ..)
  obtain ⟨hm,M,hb⟩ := coeff_bound S A hA hn T t hh k x hx hβ p
  have hp : ∀ᵐ v ∂ν, ((preState X v).mass:ℝ) ≤ n :=
    (stopped_state S.paths hA (a.val*γ) n T t).mono fun _ hv => hv.1
  have hu (j) : SmoothSum (U j) := weighted_smooth (hs j) h k x
  obtain ⟨i₁,l₁,t₁⟩ := slot_mean (K := V) hm hb hp hu h₁ (fun j => slot_integrable S A hA n T t (hu j))
  obtain ⟨i₂,l₂,t₂⟩ := slot_mean (K := transposeK V) (R := fun j => transposeK (U j))
    hm hb hp (fun j => (hu j).swap) h₂ (fun j => slot_integrable S A hA n T t (hu j).swap)
  have eq (K) : slotTerm X u B h k x K = fun v =>
      C v * heatSlot (weightedKernel h k x K) (preState X v) +
      C v * heatSlot (transposeK (weightedKernel h k x K)) (preState X v) := by
    funext v; exact mul_add ..
  have hi' (j) : Integrable (slotTerm X u B h k x (R j)) ν := by
    rw [eq]; exact (i₁ j).add (i₂ j)
  have he (j) := StableHeatResult.finite_result S A hA hn T t hh hc k x hx hβ p (hs j) i (hi' j)
  refine result_limit S A hA hn T t hh hc k x hx hβ p i ht ?_ he
  rw [eq,integral_add l₁ l₂]
  exact (t₁.add t₂).congr fun j => by
    rw [eq]
    exact (integral_add (i₁ j) (i₂ j)).symm

theorem normalized_result (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) {c : ℝ} (hc : 0 < c) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4)
    {G : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ G) (hu : ∀ p, |G p| ≤ 1)
    (hb : NTA.BoundedDerivatives G) :
    let σ := shapeStop X u A (a.val*γ) n T t
    let B := Bsharp x₀ β p
    let K := fun y z => G (y,z)
    StableHeatResult.Result P μ X u a γ σ T B i c h k x K (∫ v, slotTerm X u B h k x K v ∂stopped P σ) := by
  intro σ B K
  obtain ⟨R,hr⟩ := NTA.normalized_tensor_approximation (hA.trans_le hh) x hf hu hb
  obtain ⟨h₁,h₂⟩ := hr.heat_slots hf k
  have ht : Approx R K := ⟨fun j => ⟨(hr.sums j).cont.measurable,hr.unit j⟩,
    ⟨hf.continuous.measurable,fun y z => hu (y,z)⟩,hr.pointwise⟩
  exact fixed_smoothing S A hA hn T t hh hc k x hx hβ p i ht hr.sums h₁ h₂

theorem smooth_result (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) {c : ℝ} (hc : 0 < c) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4)
    {φ : ℝ → ℝ} {η : ℝ}
    (hf : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hnn : ∀ r, 0 ≤ φ r)
    (hi : (∫ r, φ r) = 1) (hη : 0 < η) :
    let σ := shapeStop X u A (a.val*γ) n T t
    let B := Bsharp x₀ β p
    let K := smooth c h φ η
    StableHeatResult.Result P μ X u a γ σ T B i c h k x K (∫ v, slotTerm X u B h k x K v ∂stopped P σ) := by
  obtain ⟨_,hd',hp,h₀⟩ := dilate_data hf.continuous hk hnn hi hη
  have hd := dilated_smooth hf η
  have hl : (0:ℝ) ≤ 119/100 := by norm_num
  exact normalized_result S A hA hn T t hh hc k x hx hβ p i
    (G := plane (smoothCusp (119/100) (dilate φ η)) (Real.sqrt (c/h)))
    (smooth_plane (Real.sqrt (c/h)) (smooth_cusp (119/100) hd hd'))
    (plane_unit (Real.sqrt (c/h)) hl hd.continuous hd' hp h₀)
    (cusp_bounded (Real.sqrt (c/h)) hl hd hd' hp h₀)

theorem sharp_result_of_bump (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) {c : ℝ} (hc : 0 < c) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4)
    {φ : ℝ → ℝ} (hf : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hnn : ∀ r, 0 ≤ φ r)
    (hi : (∫ r, φ r) = 1) (hs : ∀ r, 1 ≤ |r| → φ r = 0) :
    let σ := shapeStop X u A (a.val*γ) n T t
    let B := Bsharp x₀ β p
    Integrable (sharpSlot X u B c h k x) (stopped P σ) ∧
    StableHeatResult.Result P μ X u a γ σ T B i c h k x (sharp c h x)
      (∫ v, sharpSlot X u B c h k x v ∂stopped P σ) := by
  intro σ B
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  have he (j) : 0 < ε j := by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall he⟩
  have hA' : Approx (fun j => smooth c h φ (ε j)) (sharp c h x) := by
    refine ⟨fun j => smooth_good c h hf.continuous hk hnn hi (he j),sharp_good c h x,fun y z => ?_⟩
    rw [sharp_eq]
    exact (smooth_limit hf.continuous hk hnn hi (by norm_num : (0:ℝ) ≤ 119/100)
      (Real.sqrt (c/h)*(y-z))).comp ht
  have hp := original_weighted_heat_pass S.paths hA (a.val*γ) n hn T t hh k x hc
    hf.continuous hk hnn hi hs hx hβ p
  exact ⟨hp.2.1, result_limit S A hA hn T t hh hc k x hx hβ p i hA'
    (q := fun j => ∫ v, slotTerm X u B h k x (smooth c h φ (ε j)) v ∂stopped P σ)
    (hp.2.2.comp ht)
    (fun j => smooth_result S A hA hn T t hh hc k x hx hβ p i hf hk hnn hi (he j))⟩

theorem sharp_result (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) {c : ℝ} (hc : 0 < c) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4) :
    let σ := shapeStop X u A (a.val*γ) n T t
    let B := Bsharp x₀ β p
    Integrable (sharpSlot X u B c h k x) (stopped P σ) ∧
    StableHeatResult.Result P μ X u a γ σ T B i c h k x (sharp c h x)
      (∫ v, sharpSlot X u B c h k x v ∂stopped P σ) := by
  let b : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  have hs (r : ℝ) (hr : 1 ≤ |r|) : b.normed volume r = 0 := by
    by_contra h
    have he : r ∈ Function.support (b.normed volume) := h
    rw [b.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at he
    exact hr.not_gt he
  exact sharp_result_of_bump S A hA hn T t hh hc k x hx hβ p i
    (b.contDiff_normed (n := ⊤)) b.hasCompactSupport_normed b.nonneg_normed b.integral_normed hs

#print axioms result_limit
#print axioms fixed_smoothing
#print axioms normalized_result
#print axioms sharp_result
end Unified.DotTakeover.StableSharpResult
