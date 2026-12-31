import Actual.Observed
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open Stable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {v : Paths.Field Ω} {a γ : ℝ} {g : Test} {N K m : ℕ} {c : Node}
variable {E : Type*} {read : E → ℝ≥0 → ℝ → ℝ≥0} {X : Ω → E} {idx : Record} {A : Ω → ArrayR}

variable {ι : Stable.Index} {k : ℕ}

def Within (N : ℕ) (g : Test) :=
  ∀ z : ℝ≥0 × ℝ, z.1 ∉ Ioo 0 (N:ℝ≥0) → g z = 0

theorem measurable_part (b : Scheme a) (γ : ℝ) (hg : Good g)
    (hv : Paths.PredictableField F.predictable v) (k : ℕ) (ω : Ω) :
    Measurable (part b γ g (slices v) k ω) := by
  have hm : Measurable (fun z : Plane => v z.1.toNNReal ω z.2) :=
    (SHEClosed.Weighted.field_measurable F hv).comp (measurable_const.prodMk measurable_id)
  exact (hg.1.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).mul
    (clip_meas b γ k measurable_snd hm)

theorem active_window (L : Layer ι k) (b : Scheme a) (h : Admissible a γ)
    (hg : Good g) (ht : Within N g) (hv : Paths.PredictableField F.predictable v) :
    SimpleWindow ι F (lift (weight L) (part b γ g (slices v) k)) := by
  obtain ⟨M,hM⟩ := hg.2
  refine ⟨lift_pred (field_pred hv b γ hg k) (weight_meas _),⟨M * (k:ℝ)^γ * k,?_⟩,
    ⟨active L N,?_⟩⟩
  · intro z
    rw [lift,norm_mul]
    have hu := clipped (read:=slices v) b h.pos h.sub.le hM k z.1
      ((z.2.1:ℝ),z.2.2.1)
    exact mul_le_mul hu (weight_bound L _) (norm_nonneg _) ((norm_nonneg _).trans hu)
  · intro z hz
    by_cases ht' : z.2.1 ∈ Ioo 0 (N:ℝ≥0)
    · by_cases hx : |z.2.2.1| ≤ k
      · have hm : z.2.2.2 ∉ L.S := fun hS => hz ⟨⟨ht'.1,ht'.2.le⟩,abs_le.mp hx,hS⟩
        simp [lift,weight,hm]
      · simp [lift,part,Conditional.coefficient,hx]
    · simp [lift,part,ht (z.2.1,z.2.2.1) ht']

variable [IsProbabilityMeasure P] {D : MarkedPRM ι P F}

def pre (D : MarkedPRM ι P F) (L : Layer ι k) (b : Scheme a) (γ : ℝ) (v : Paths.Field Ω) :=
  finiteNoise (fun ω => select L (D.N ω)) (select L (intensity ι)) (marked b γ k v)

theorem pre_eq (D : MarkedPRM ι P F) (L : Layer ι k) (b : Scheme a) (γ : ℝ)
    (hg : Good g) (ht : Within N g) (hv : Paths.PredictableField F.predictable v) :
    pre D L b γ v g = D.value (lift (weight L) (part b γ g (slices v) k)) N := by
  funext ω
  let G := fun z : Point => g (z.1,z.2.1) * (Conditional.coefficient b γ k z.2.1 (v z.1 ω z.2.1)).toReal
  have hm : Measurable G := by
    have hu : Measurable (fun z : Point => v z.1 ω z.2.1) :=
      (predictable_measurable F hv).comp (show Measurable (fun z : Point => ((z.1,ω),z.2.1)) by fun_prop)
    exact (hg.1.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (clip_meas b γ k (measurable_fst.comp measurable_snd) hu)
  have he (ν : Measure Point) :
      finiteRead (select L ν) (marked b γ k v ω) g =
      ∫ z in {z : Point | z.1 ≤ N}, lift (weight L) (part b γ g (slices v) k) (ω,z) ∂ν := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine Eq.trans ?_ ((select_read L ν hm).trans ?_)
      · simp only [finiteRead,marked,G,mul_assoc]
      · simp only [lift,part,relabel,Prod.map,id_eq,G,slices,Real.toNNReal_coe]
    · intro z hz
      simp [lift,part,ht (z.1,z.2.1) (fun h => hz h.2.le)]
  exact congrArg₂ (· - ·) (he (D.N ω)) (he (intensity ι))

variable [F.IsComplete P] [F.IsRightContinuous]

omit [F.IsRightContinuous] in
theorem pre_meas (D : MarkedPRM ι P F) (L : Layer ι k) (b : Scheme a) (h : Admissible a γ)
    (hg : Good g) (ht : Within N g) (hv : Paths.PredictableField F.predictable v) :
    Measurable (pre D L b γ v g) := by
  rw [pre_eq D L b γ hg ht hv]
  exact (D.value_adapted (active_window L b h hg ht hv) N).mono (F.le _) le_rfl

theorem pre_accurate [TopologicalSpace E] (L : Layer ι k)
    (ha : Recorded P idx A (fun ω => select L (D.N ω)) (select L (intensity ι)))
    (b : Scheme a) (h : Admissible a γ) (hg : Good g) (ht : Within N g)
    (hr : Coords read) (hx : represents P read X v) (hv : Paths.PredictableField F.predictable v)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hw : ScaleBound ι (weight L) a C)
    {ε : ℝ} (he : 0 < ε) {η d : ℝ≥0∞} (hd : modulus ε (C * d^a + d) ≤ η) :
    Accurate P idx b γ g read N X A (pre D L b γ v g) (part b γ g read k) ε η d :=
  change_paths b γ g hr hx hv (Or.inl ⟨k,rfl,rfl⟩)
    (jump_accurate (weight_meas L) hC hw (observed (D:=D) L ha) b h hg hv
      (measurable_part b γ hg hv k) (window_integral D (active_window L b h hg ht hv))
      (EventuallyEq.of_eq (pre_eq D L b γ hg ht hv)) he hd)

end SHEClosed.Actual.Limit
