import SHEUnified.R3.ActualJumpRate

open MeasureTheory Set Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {Ω : Type} {q : ℝ≥0 × Ω → ℝ}
    {v : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞}

/-- A nonnegative predictable test of the accepted mass mark. -/
def thinTest (q : ℝ≥0 × Ω → ℝ) (v : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞) :
    Unified.Theory13.Test Ω :=
  fun p => if 0 < p.2.2 ∧ p.2.2 ≤ q p.1 then v (p.1,p.2.1) else 0

theorem thin_axis (q : ℝ≥0 × Ω → ℝ) (v : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞)
    (p : ℝ≥0 × Ω) (z : ℝ) :
    (∫⁻ a, thinTest q v (p,z,a)) = v (p,z) * ENNReal.ofReal (q p) := by
  have he : (fun a => thinTest q v (p,z,a)) =
      (Ioc 0 (q p)).indicator (fun _ => v (p,z)) := by
    funext a
    by_cases ha : 0 < a ∧ a ≤ q p <;> simp [thinTest,indicator,mem_Ioc,ha]
  rw [he,lintegral_indicator measurableSet_Ioc,setLIntegral_const,Real.volume_Ioc,sub_zero]

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {D : Finset ℤ} {L : Model D} {N : ℤ → Ω → Measure Raw} {V W : Start D → ChainField Ω}

theorem thin_predictable (hq : Measurable[F.predictable] q)
    (hv : Measurable[F.predictable.prod inferInstance] v) :
    Measurable[F.predictable.prod inferInstance] (thinTest q v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ha : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.2.2) := measurable_snd.snd
  exact Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) ha).inter
    (measurableSet_le ha (hq.comp measurable_fst)))
    (hv.comp (measurable_fst.prodMk measurable_snd.fst)) measurable_const

/-- Compensation of the actual finite jump list for arbitrary nonnegative
predictable tests, including unbounded tests. The mask z ≥ ε is part of
the measure. The right-hand side uses the exact pre-jump rate, with no
global deterministic rate bound or higher moment condition. -/
theorem actual_jump_intensity [IsProbabilityMeasure P] (C : CommonDriver L P F N)
    (H : StrongFamily L P F N V W) (x : Start D) (i : ↥D) (T : ℝ≥0)
    (hv : Measurable[F.predictable.prod inferInstance] v) :
    let J := fun ω => ((actualList L N (W x) i T ω).map (fun p => v ((p.1,ω),p.2.1))).sum
    AEMeasurable J P ∧
      (∫⁻ ω, J ω ∂P) =
        ∫⁻ ω, ∫⁻ s, ∫⁻ z, v ((s,ω),z) *
          ENNReal.ofReal (L.l * L.e i.val * (W x (s,ω) i.val) ^ L.α)
          ∂L.κ.restrict (Ici L.ε) ∂dt T ∂P := by
  let q := jumpRate L (W x) i
  let J := fun ω => ((actualList L N (W x) i T ω).map (fun p => v ((p.1,ω),p.2.1))).sum
  have hq : Measurable[F.predictable] q := predictable_rate H x i
  obtain ⟨hm,he⟩ := (driver_windows C T).2.2.2.1 i.val i.property _ (thin_predictable hq hv)
  have eq : J =ᵐ[P] Unified.Theory13.raw (window T N i.val) (thinTest q v) := by
    filter_upwards [actual_records C H] with ω hw
    have hrec := (hw x i T).1
    unfold J Unified.Theory13.raw
    have hsec := Events.accept_section (predictable_rate H x i) ω
    rw [← hrec.lintegral,window,← Measure.restrict_restrict hsec,
      ← lintegral_indicator hsec]
    apply lintegral_congr
    intro p
    by_cases hp : 0 < p.2.2 ∧ p.2.2 ≤ jumpRate L (W x) i (p.1,ω) <;>
      simp [thinTest,indicator,Events.accept,q,hp]
  refine ⟨hm.congr eq.symm,(lintegral_congr_ae eq).trans ?_⟩
  simp_rw [thin_axis] at he
  exact he

end SHEUnified.R3
