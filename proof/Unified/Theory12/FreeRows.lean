import Unified.Theory12.LocalRead

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {T η : ℝ}

theorem free_rows {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {s y b : α → ℝ} (hT : 0 < T) (hs : Measurable s) (hy : Measurable y)
    (hb : Measurable b) (hi : MemLp b 2 μ) :
    Measurable (fun z : α × ℝ × ℝ => freeImpulse T (s z.1) (y z.1) z.2 * b z.1) ∧
    Integrable (fun z : α × ℝ × ℝ => (freeImpulse T (s z.1) (y z.1) z.2 * b z.1)^2)
      (μ.prod volume) := by
  let g (z : α × ℝ × ℝ) := gridImpulse 1 T (s z.1) (y z.1) z.2 * b z.1
  have hm : Measurable g := by
    have hq : Measurable (fun z : α × ℝ × ℝ => z.2 + (-s z.1, (0:ℝ))) :=
      measurable_snd.add ((hs.comp measurable_fst).neg.prodMk measurable_const)
    unfold g gridImpulse Set.indicator
    exact (Measurable.ite (hq (slab_measurable T)) (density_joint 1 hq.fst hq.snd
      (hy.comp measurable_fst)) measurable_const).mul (hb.comp measurable_fst)
  have hg : MemLp g 2 (μ.prod volume) := by
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    have h := grid_square (Nat.succ_pos 0) hT (le_refl 0) hs hy hb
      (μ := μ) (by simpa [weight] using hi.integrable_sq)
    simp only [damped,weight,zero_mul,neg_zero,Real.exp_zero,one_mul] at h
    exact h
  have hn := noiseErr_measurable 1 T hs hy hb
  have hu := (memLp_two_iff_integrable_sq hn.aestronglyMeasurable).mpr
    (noiseErr_integrable hT (Nat.succ_pos 0) hs hy hb hi)
  have he : (fun z : α × ℝ × ℝ => freeImpulse T (s z.1) (y z.1) z.2 * b z.1) =
      g - (fun z => noiseErr 1 T s y b z.2 z.1) := by
    ext z
    simp only [Pi.sub_apply,noiseErr, ← impulse_difference, g]
    ring
  have hi' := hg.sub hu
  rw [← he] at hi'
  exact ⟨he.symm ▸ hm.sub hn, hi'.integrable_sq⟩

def initialHeat (μ : Measure ℝ) (T : ℝ) (p : ℝ × ℝ) := ∫ y, freeImpulse T 0 y p ∂μ

theorem initialHeat_eq (μ : Measure ℝ) {p : ℝ × ℝ} (hp : p ∈ slab T) :
    initialHeat μ T p = lineStart μ p := by
  unfold initialHeat lineStart
  have he : p + (-(0:ℝ), (0:ℝ)) = p := by ext <;> simp
  simp only [freeImpulse,he,Set.indicator_of_mem hp]

theorem initialHeat_L2 (μ : Measure ℝ) [IsFiniteMeasure μ] (hT : 0 < T) :
    Integrable (fun p => initialHeat μ T p ^ 2) := by
  have hh := free_rows hT (measurable_const (a := (0:ℝ))) measurable_id measurable_const
    (show MemLp (fun _ : ℝ => (1:ℝ)) 2 μ from memLp_const 1)
  simp only [mul_one,id_eq] at hh
  exact starts_integrable (K := fun y p => freeImpulse T 0 y p) hh.1 hh.2

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {u : ℝ≥0 → Ω → ℝ → ℝ} {ξ γ : ℝ}

theorem ray_sections (hT : 0 < T) (hu : PredictableField F u)
    (hi : MemLp (burn T ξ γ u) 2 (planeNoise P)) :
    ∀ᵐ p ∂volume, MemLp (ray T ξ γ u p) 2 (planeNoise P) := by
  have hh := free_rows hT measurable_fst measurable_snd.snd (burn_meas T ξ γ hu) hi
  filter_upwards [hh.2.prod_left_ae] with p hp
  exact (memLp_two_iff_integrable_sq
    (hh.1.comp measurable_prodMk_right).aestronglyMeasurable).mpr hp

theorem frame_stop_L2 [F.IsRightContinuous] (T : ℝ) (hu : PredictableField F u) (k : ℕ) :
    MemLp (frame T (stopField (energyStop u k) u)) 2 (planeNoise P) := by
  refine (hu.memLp_energyStop (P := P) k).mono
    (window_pred T (hu.stopField (hu.isStoppingTime_energyStop k))).measurable_zeroExtend.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  unfold frame zeroExtendField window
  split_ifs <;> simp

theorem frame_sections (hi : MemLp (frame T u) 2 (planeNoise P))
    (hu : PredictableField F u) :
    ∀ᵐ p ∂volume, MemLp (row (frame T u) p) 2 P := by
  have h := hi.comp_measurePreserving (scatter_preserves P)
  filter_upwards [h.integrable_sq.prod_right_ae] with p hp
  exact (memLp_two_iff_integrable_sq ((window_pred T hu).measurable_zeroExtend.comp
    (show Measurable (fun ω => (p.1,ω,p.2)) by fun_prop)).aestronglyMeasurable).mpr hp

end Unified.Theory12
