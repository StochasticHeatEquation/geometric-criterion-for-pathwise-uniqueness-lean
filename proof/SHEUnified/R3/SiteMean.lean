import SHEUnified.R3.PositiveMean
import Unified.Theory14.UsualSource

open MeasureTheory Filter Topology Set Unified.Theory13 Unified.Theory14
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {L : Dual.Model D} {T : ℝ≥0}
    {N : ℤ → Ω → Measure Dual.Raw} {R : ℝ} {τ : Ω → WithTop ℝ≥0}
    {x u : ℝ≥0 × Ω → ℤ → ℝ}

/-- Only information up to the crossing is used. There is no post-jump
bound, no terminal equation, and no family of stopped approximations. -/
theorem stopped_threshold (L : Dual.Model D)
    (hτ : IsStoppingTime F τ)
    (hx : ∀ s : ℝ≥0, ∀ j ∈ D, Measurable[F s] (fun ω => x (s,ω) j))
    (hR : 0 ≤ R)
    (hpre : ∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) < τ ω →
      (∀ j ∈ D, 0 ≤ x (s,ω) j) ∧ mass D L.l (x (s,ω)) < R)
    (hleft : ∀ ω (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ τ ω → ∀ j ∈ D,
      Tendsto (fun r => x (r,ω) j) (𝓝[<] s) (𝓝 (u (s,ω) j)))
    (i : ↥D) :
    Measurable[F.predictable] (Events.threshold L τ u i.val) ∧
    ∀ p, 0 ≤ Events.threshold L τ u i.val p ∧
      Events.threshold L τ u i.val p ≤ L.l * (R / L.l) ^ L.α := by
  have hw : Measurable[F.predictable] (fun p => live τ u p i.val) := by
    simp only [live, ite_apply, Pi.zero_apply]
    exact stopped_left (x := fun p => x p i.val) (u := fun p => u p i.val) hτ
      (fun s => hx s i.val i.property) (fun ω s hs ht => hleft ω s hs ht i.val i.property)
  constructor
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurable_const.mul (hw.pow_const L.α)
  · intro p
    obtain ⟨hp,hm⟩ := before_bound hR hpre hleft p
    exact threshold L.hl L.hα hp hm i.property (L.binary i.val i.property)

variable [IsProbabilityMeasure P]

/-- The real sum of the accepted marks has the actual compensator mean,
including the crossing jump. It is integrable with only a first moment. -/
theorem single_site_mean
    (H : Dual.SitePRM P L T (Dual.positive N))
    (hN : ∀ j ∈ D, HasCompensator P F (clock T) (L.κ.restrict (Ici L.ε)) (N j))
    (hτ : IsStoppingTime F τ)
    (hx : ∀ s : ℝ≥0, ∀ j ∈ D, Measurable[F s] (fun ω => x (s,ω) j))
    (hR : 0 ≤ R)
    (hpre : ∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) < τ ω →
      (∀ j ∈ D, 0 ≤ x (s,ω) j) ∧ mass D L.l (x (s,ω)) < R)
    (hleft : ∀ ω (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ τ ω → ∀ j ∈ D,
      Tendsto (fun r => x (r,ω) j) (𝓝[<] s) (𝓝 (u (s,ω) j)))
    (i : ↥D) :
    let B := L.l * (R / L.l) ^ L.α
    let q := Events.threshold L τ u i.val
    let b := ∫ z in Ici L.ε, z ∂L.κ
    let J := fun ω => ((Events.acceptedList (N i.val) B q ω).map (fun p => p.2.1)).sum
    (∀ᵐ ω ∂P, Events.rawJump (N i.val) q ω < ∞ ∧
      (Events.rawJump (N i.val) q ω).toReal = J ω) ∧
    Integrable J P ∧ Integrable (loss (clock T) b q) P ∧
    (∫ ω, J ω ∂P) = (∫ ω, loss (clock T) b q ω ∂P) ∧
    (∫ ω, J ω ∂P) ≤ (T : ℝ) * b * L.l * (R / L.l) ^ L.α := by
  let B := L.l * (R / L.l) ^ L.α
  let q := Events.threshold L τ u i.val
  let b := ∫ z in Ici L.ε, z ∂L.κ
  let J := fun ω => ((Events.acceptedList (N i.val) B q ω).map (fun p => p.2.1)).sum
  have hs := stopped_threshold L hτ hx hR hpre hleft i
  have hq : Measurable[F.predictable] q := hs.1
  have hb : ∀ p, 0 ≤ q p ∧ q p ≤ B := hs.2
  obtain ⟨hfin,hj,ha,he⟩ := compensate_site L T (hN i.val i.property) hq hb
  have hjump : (fun ω => (raw (N i.val) (accepted q) ω).toReal) =ᵐ[P] J := by
    filter_upwards [Events.jump_eq H i hq (fun p => (hb p).2)] with ω h
    rw [Source.same_jump,Source.same_list] at h
    exact h
  have hmean : (∫ ω, J ω ∂P) = ∫ ω, loss (clock T) b q ω ∂P :=
    (integral_congr_ae hjump.symm).trans he
  refine ⟨hfin.and hjump,hj.congr hjump,ha,hmean,hmean.trans_le ?_⟩
  have hz : ∀ᵐ z ∂L.κ.restrict (Ici L.ε), 0 ≤ z :=
    (ae_restrict_mem measurableSet_Ici).mono fun _ h => L.hε.le.trans h
  have hm : 0 ≤ b := integral_nonneg_of_ae hz
  have hc : (clock T).real univ = T := by
    rw [measureReal_def, clock, Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.toReal_ofReal (NNReal.coe_nonneg T)
  calc
    _ ≤ ∫ _ω, (∫ _s, b * B ∂clock T) ∂P := by
      refine integral_mono ha (integrable_const _) fun ω => ?_
      unfold loss
      exact integral_mono_of_nonneg (ae_of_all _ fun s => mul_nonneg hm (hb (s,ω)).1)
        (integrable_const _) (ae_of_all _ fun s =>
          mul_le_mul_of_nonneg_left (hb (s,ω)).2 hm)
    _ = _ := by
      rw [integral_const, integral_const, hc, probReal_univ, one_smul, smul_eq_mul]
      unfold B b
      ring

/-- No distribution or randomization on the nonpositive axis is needed. -/
theorem positive_site_mean
    (H : Dual.SitePRM P L T (Dual.positive N))
    (hc : PositiveCompensation L T P F N)
    (hτ : IsStoppingTime F τ)
    (hx : ∀ s : ℝ≥0, ∀ j ∈ D, Measurable[F s] (fun ω => x (s,ω) j))
    (hR : 0 ≤ R)
    (hpre : ∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) < τ ω →
      (∀ j ∈ D, 0 ≤ x (s,ω) j) ∧ mass D L.l (x (s,ω)) < R)
    (hleft : ∀ ω (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ τ ω → ∀ j ∈ D,
      Tendsto (fun r => x (r,ω) j) (𝓝[<] s) (𝓝 (u (s,ω) j)))
    (i : ↥D) :
    let B := L.l * (R / L.l) ^ L.α
    let q := Events.threshold L τ u i.val
    let b := ∫ z in Ici L.ε, z ∂L.κ
    let J := fun ω => ((Events.acceptedList (N i.val) B q ω).map (fun p => p.2.1)).sum
    (∀ᵐ ω ∂P, Events.rawJump (N i.val) q ω < ∞ ∧
      (Events.rawJump (N i.val) q ω).toReal = J ω) ∧
    Integrable J P ∧ Integrable (loss (clock T) b q) P ∧
    (∫ ω, J ω ∂P) = (∫ ω, loss (clock T) b q ω ∂P) ∧
    (∫ ω, J ω ∂P) ≤ (T : ℝ) * b * L.l * (R / L.l) ^ L.α := by
  have he : Dual.SitePRM P L T (Dual.positive (extendInput L T N)) := by
    rw [positive_extend]
    exact H
  have h := single_site_mean he (extend_compensator hc) hτ hx hR hpre hleft i
  have hj (ω : Ω) : Events.rawJump (extendInput L T N i.val) (Events.threshold L τ u i.val) ω =
      Events.rawJump (N i.val) (Events.threshold L τ u i.val) ω := by
    rw [← Source.same_jump (extendInput L T N), positive_extend, Source.same_jump]
  have hl : Events.acceptedList (extendInput L T N i.val) (L.l * (R / L.l) ^ L.α)
      (Events.threshold L τ u i.val) = Events.acceptedList (N i.val)
        (L.l * (R / L.l) ^ L.α) (Events.threshold L τ u i.val) := by
    rw [← Source.same_list (extendInput L T N), positive_extend, Source.same_list]
  simpa only [hl,hj] using h

end SHEUnified.R3
