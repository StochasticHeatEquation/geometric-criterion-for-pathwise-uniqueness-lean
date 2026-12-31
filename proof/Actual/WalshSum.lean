import Actual.WalshStep
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open SheTheorem Gaussian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {v : Paths.Field Ω} {a γ : ℝ} {g : Test} {N K m : ℕ} {c : Node}
variable [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {H G : ℝ≥0 → Ω → ℝ → ℝ} {T : ℝ≥0} {idx : Record} {A : Ω → ArrayR}

theorem evaluates_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ≥0 → Ω → ℝ → ℝ}
    {Y : ι → Ω → ℝ} (hi : ∀ i ∈ s, Evaluates W T (f i) (Y i)) :
    Evaluates W T (∑ i ∈ s, f i) (∑ i ∈ s, Y i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using eval_zero W T
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs,Finset.sum_insert hs]
    exact evaluates_add (hi i (by simp)) (ih (fun j hj => hi j (Finset.mem_insert_of_mem hj)))

theorem eval_proxy (hA : WhiteRecord W idx A) (b : Scheme 2)
    (h : Admissible 2 γ) (hg : Good g) (hv : Paths.PredictableField F.predictable v)
    (N K m : ℕ) :
    Evaluates W N (sample (stencil b γ g (slices v) N K m))
      (fun ω => proxy idx b γ g (slices v) N K m (ω,A ω)) := by
  let p := part b γ g (slices v) K
  let η := fun c ω => coeff m c (p ω)
  let f := fun c => (cell m c).field (start m c) (stop m c) (η c)
  let Y := fun c ω => η c ω * A ω (idx m c)
  have he : sample (stencil b γ g (slices v) N K m) = ∑ c ∈ grid N K m, f c := by
    funext s ω x
    simp only [sample,stencil,simple,Finset.sum_apply]
    refine Finset.sum_congr rfl fun c hc => ?_
    exact congrFun (congrFun (congrFun (sample_eq (m:=m) (fits hc).1 (η c)) s) ω) x
  have hy : (fun ω => proxy idx b γ g (slices v) N K m (ω,A ω)) = ∑ c ∈ grid N K m, Y c := by
    funext ω
    simp only [Finset.sum_apply,proxy,productSum,Y,η,p]
  rw [he,hy]
  apply evaluates_sum
  intro c hc
  obtain ⟨M,hM⟩ := hg.2
  have hb (ω) : ‖η c ω‖ ≤ M * (K:ℝ)^γ :=
    past_bound (clipped (read:=slices v) b h.pos h.sub.le hM K ω) _ _
  have hm : Measurable[F (start m c)] (η c) := past_meas hv b γ hg K (fits hc).1 _
  have hi : MemLp (η c) 2 P :=
    MemLp.of_bound (hm.mono (F.le _) le_rfl).aestronglyMeasurable _ (ae_of_all _ hb)
  obtain ⟨hp,hs,he'⟩ := eval_cell W (cell m c) (start_le m c) (stop_le hc) hm hi
  refine ⟨hp,hs,?_⟩
  filter_upwards [he',hA m c (fits hc).1] with ω hw he''
  change _ = η c ω * A ω (idx m c)
  rw [hw,blockIntegral,← he'']
  ring

theorem stop_diff (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
    (hp : PredictableField F H) (hl : LocallySquareIntegrable P H)
    (hq : PredictableField F G) (hs : Square P G)
    {τ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime F τ)
    (hf : PredictableField F (H-G)) (hd : Square P (stopField τ (H-G))) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ τ ω →
      localIntegral W hp hl T ω - integralUpTo W hq hs T ω =
      integralUpTo W (hf.stopField ht) hd T ω := by
  have he : stopField τ H = stopField τ (H-G) + stopField τ G := by
    funext t ω x
    simp only [stopField,Pi.sub_apply,Pi.add_apply]
    split_ifs <;> simp
  have hi : Square P (stopField τ H) := by
    rw [he,Square,extend_add]
    exact MemLp.add hd (stopField_memLp ht hs)
  have ha : integralUpTo W (hp.stopField ht) hi T =
      integralUpTo W (hf.stopField ht) hd T +
        integralUpTo W (hq.stopField ht) (stopField_memLp ht hs) T := by
    have hsum : PredictableField F (stopField τ (H-G) + stopField τ G) := he ▸ hp.stopField ht
    rw [← integral_add W (hf.stopField ht) (hq.stopField ht) hd (stopField_memLp ht hs) hsum (he ▸ hi) T]
    congr 1
  filter_upwards [localIntegral_agrees_stop W hp hl ht hi T,
    integralUpTo_agrees_stop W hq hs ht T,Lp.coeFn_add (integralUpTo W (hf.stopField ht) hd T)
      (integralUpTo W (hq.stopField ht) (stopField_memLp ht hs) T)] with ω h1 h2 h3 ht'
  rw [h1 ht',h2 ht',ha,h3,Pi.add_apply,add_sub_cancel_right]
end SHEClosed.Actual.Limit
