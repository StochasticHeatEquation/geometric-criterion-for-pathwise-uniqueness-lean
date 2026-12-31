import Actual.JointLaw
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open SheTheorem
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {v : Paths.Field Ω} {a γ : ℝ} {g : Test} {N K m : ℕ} {c : Node}
variable [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {H G : ℝ≥0 → Ω → ℝ → ℝ} {T : ℝ≥0} {idx : Record} {A : Ω → ArrayR}

def WhiteRecord (W : WhiteNoise P F) (idx : Record) (A : Ω → ArrayR) :=
  ∀ m c, 2 ≤ c.1 → ∀ᵐ ω ∂P,
    Real.sqrt 2 * W.value ((cell m c).rectangle (start m c) (stop m c)) ω = A ω (idx m c)

def Square (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ → ℝ) :=
  MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume))

def Evaluates (W : WhiteNoise P F) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (Y : Ω → ℝ) :=
  ∃ (hp : PredictableField F H) (hm : Square P H), ∀ᵐ ω ∂P,
    Real.sqrt 2 * integralUpTo W hp hm T ω = Y ω

omit mΩ in
theorem extend_add (H G : ℝ≥0 → Ω → ℝ → ℝ) :
    zeroExtendField (H+G) = zeroExtendField H + zeroExtendField G := by
  funext z
  simp only [zeroExtendField,Pi.add_apply]
  split_ifs <;> simp

theorem integral_add (W : WhiteNoise P F) (hH : PredictableField F H) (hG : PredictableField F G)
    (hm : Square P H) (hn : Square P G) (h : PredictableField F (H+G))
    (hi : Square P (H+G)) (T : ℝ≥0) :
    integralUpTo W h hi T = integralUpTo W hH hm T + integralUpTo W hG hn T := by
  unfold integralUpTo predictableIntegral
  rw [← map_add]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  change (timeWindow_memLp hi 0 T).toLp _ =
    (timeWindow_memLp hm 0 T).toLp _ + (timeWindow_memLp hn 0 T).toLp _
  rw [← MemLp.toLp_add]
  apply MemLp.toLp_congr
  filter_upwards with z
  simp only [zeroExtendField,timeWindow,Pi.add_apply]
  split_ifs <;> simp

theorem evaluates_add {Y Z : Ω → ℝ} (h : Evaluates W T H Y) (k : Evaluates W T G Z) :
    Evaluates W T (H+G) (Y+Z) := by
  obtain ⟨hp,hm,he⟩ := h
  obtain ⟨hq,hn,hf⟩ := k
  have hi : Square P (H+G) := by
    rw [Square,extend_add]
    exact MemLp.add hm hn
  have hs : PredictableField F (H+G) := Measurable.add hp hq
  refine ⟨hs,hi,?_⟩
  rw [integral_add W hp hq hm hn]
  filter_upwards [he,hf,Lp.coeFn_add (integralUpTo W hp hm T) (integralUpTo W hq hn T)]
    with ω hw hw' he'
  simp only [he',Pi.add_apply,mul_add,hw,hw']

theorem eval_zero (W : WhiteNoise P F) (T : ℝ≥0) : Evaluates W T 0 0 := by
  have hp : PredictableField F (0 : ℝ≥0 → Ω → ℝ → ℝ) := measurable_const
  have hi : Square P (0 : ℝ≥0 → Ω → ℝ → ℝ) := by
    simp [Square,show zeroExtendField (0 : ℝ≥0 → Ω → ℝ → ℝ) = 0 by
      funext z; simp [zeroExtendField]]
  have he : integralUpTo W hp hi T = 0 := by
    unfold integralUpTo predictableIntegral
    rw [← map_zero (closureIntegral W)]
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    change (timeWindow_memLp hi 0 T).toLp _ = 0
    simp [show zeroExtendField (timeWindow 0 T (0 : ℝ≥0 → Ω → ℝ → ℝ)) = 0 by
      funext z;simp [zeroExtendField,timeWindow]]
  refine ⟨hp,hi,?_⟩
  rw [he]
  simp

theorem eval_cell {s t : ℝ≥0} (W : WhiteNoise P F) (C : SpatialCell) (hst : s ≤ t)
    (ht : t ≤ T) {η : Ω → ℝ} (hm : Measurable[F s] η) (hi : MemLp η 2 P) :
    Evaluates W T (C.field s t η) (fun ω => Real.sqrt 2 * blockIntegral W C s t η ω) := by
  let G : ElementaryGrid 1 := ⟨fun _ => s,fun _ => t,fun _ => hst,by
    intro i j hij
    exact False.elim ((lt_irrefl i) (Subsingleton.elim j i ▸ hij))⟩
  let r : GridRep P F := ⟨1,G,fun _ => ⟨1,fun _ => C,fun _ => η,fun _ => hm,fun _ => hi⟩⟩
  have he : zeroExtendField (C.field s t η) = r.grid.productField r.data := by
    funext p
    have h0 := s.val_nonneg
    by_cases hu : 0 ≤ p.1
    · have h : p.1.toNNReal ∈ Ioc s t ↔ p.1 ∈ Ioc (s:ℝ) (t:ℝ) := by
        rw [mem_Ioc,← NNReal.coe_lt_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ hu,mem_Ioc]
      simp [zeroExtendField,r,G,ElementaryGrid.productField,ElementaryGrid.field,
        ElementarySlab.spatial,SpatialCell.field,hu,h]
      simp only [indicator,mem_Ioc]
      split_ifs <;> simp
    · have h : p.1 ∉ Ioc (s:ℝ) (t:ℝ) := fun h' => hu (h0.trans h'.1.le)
      simp [zeroExtendField,r,G,ElementaryGrid.productField,ElementaryGrid.field,hu,h]
  have hsq : Square P (C.field s t η) := by
    rw [Square,he]
    exact r.grid.field_memLp r.data
  have hh : timeWindow 0 T (C.field s t η) = C.field s t η := by
    funext q ω y
    by_cases he : q ∈ Ioc s t
    · have hx : q ∈ Ioc 0 T := ⟨bot_le.trans_lt he.1,he.2.trans ht⟩
      simp [timeWindow,hx]
    · simp [timeWindow,SpatialCell.field,he]
  refine ⟨C.predictable_field _ _ hm,hsq,?_⟩
  unfold integralUpTo
  rw [predictableIntegral_grid W _ _ r (EventuallyEq.of_eq (by rw [hh,he]))]
  filter_upwards [(r.grid.memLp_integral r.data W).coeFn_toLp] with ω hw
  change Real.sqrt 2 * (r.value W) ω = _
  rw [show (r.value W) ω = _ from hw]
  simp [r,G,ElementaryGrid.integral,ElementarySlab.integral]
end SHEClosed.Actual.Limit
