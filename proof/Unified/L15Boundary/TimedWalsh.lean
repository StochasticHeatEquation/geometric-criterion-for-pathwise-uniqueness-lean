import Unified.Theory05.WalshConcrete
import KilledShift45
import FarFinite

/-! Restore deterministic elapsed-time Walsh integrands to the original
white noise. The physical √2 is included in the field before stopping. -/
noncomputable section
open Unified.Theory10.Window
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open Unified Unified.DotTakeover.L44
open scoped NNReal ENNReal ProbabilityTheory
namespace SHEUnified.PairFive.Separate.Absolute
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 640
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {l v : ℝ≥0} {g : ℝ≥0 → Ω → ℝ → ℝ}

abbrev laterF (F : Filtration ℝ≥0 m) (l : ℝ≥0) :=
  Shift.filtration (τ := fun _ => l) (isStoppingTime_const F l)

def restore (l : ℝ≥0) (g : ℝ≥0 → Ω → ℝ → ℝ) (r : ℝ≥0) (z : Ω) (y : ℝ) :=
  if l < r then g (r-l) z y else 0

omit m in
theorem restore_eq (l : ℝ≥0) (g : ℝ≥0 → Ω → ℝ → ℝ) (h0 : ∀ z y, g 0 z y = 0) :
    Shift.shiftH (fun _ => l) (restore l g) = g := by
  funext s z y
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with e|h
  · subst s
    simp [Shift.shiftH,restore,h0]
  simp [Shift.shiftH,restore,h]

def active (l : ℝ≥0) : Set (ℝ≥0 × Ω) := Ioi l ×ˢ univ

theorem backward (F : Filtration ℝ≥0 m) (l : ℝ≥0) :
    @Measurable (active (Ω:=Ω) l) (ℝ≥0 × Ω)
      (MeasurableSpace.comap Subtype.val F.predictable) (laterF F l).predictable
      (fun z => (z.val.1-l,z.val.2)) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  apply measurable_generateFrom
  rintro _ (⟨B,hB,rfl⟩|⟨s,B,hB,rfl⟩)
  · have eq : (fun z : active (Ω:=Ω) l => (z.val.1-l,z.val.2)) ⁻¹'
        ({⊥} ×ˢ B) = ∅ := by
      ext z
      have hp : 0 < z.val.1-l := tsub_pos_of_lt z.property.1
      simp [hp.ne']
    rw [eq]
    exact MeasurableSet.empty
  · have eq : (fun z : active (Ω:=Ω) l => (z.val.1-l,z.val.2)) ⁻¹'
        (Ioi s ×ˢ B) = Subtype.val ⁻¹' (Ioi (l+s) ×ˢ B) := by
      ext z
      simp only [mem_preimage,mem_prod,mem_Ioi,lt_tsub_iff_left]
    rw [eq]
    change MeasurableSet[Shift.filtration (τ:=fun _ => l) (isStoppingTime_const F l) s] B at hB
    rw [Shift.const] at hB
    exact measurable_subtypeVal (measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=l+s) hB)

theorem restore_pred (pg : PredictableField (laterF F l) g) :
    PredictableField F (restore l g) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let S := active (Ω:=Ω) l
  have hs : MeasurableSet S :=
    measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=l) MeasurableSet.univ
  let e : S × ℝ → (ℝ≥0 × Ω) × ℝ := Prod.map Subtype.val id
  have he : MeasurableEmbedding e := (MeasurableEmbedding.subtypeVal hs).prodMap .id
  let b : S × ℝ → ℝ := fun z => g (z.1.val.1-l) z.1.val.2 z.2
  have hb : Measurable b :=
    Measurable.comp pg ((backward F l).prodMap (measurable_id (α:=ℝ)))
  have hm := he.measurable_extend hb (g':=fun _ => (0:ℝ)) measurable_const
  unfold PredictableField
  convert hm using 1
  ext z
  by_cases hz : l < z.1.1
  · have heq : e (⟨z.1,⟨hz,trivial⟩⟩,z.2) = z := by simp [e]
    rw [← heq,he.injective.extend_apply]
    simp [e,b,restore,hz]
  · have hnr : z ∉ Set.range e := by
      rintro ⟨y,rfl⟩
      exact hz y.1.property.1
    rw [Function.extend_apply' _ _ _ hnr]
    simp [restore,hz]

omit m in
theorem restore_clock (l : ℝ≥0) (g : ℝ≥0 → Ω → ℝ → ℝ) (h0 : ∀ z y, g 0 z y = 0)
    (t : ℝ≥0) (z : Ω) :
    pathEnergy (restore l g) (l+t) z = pathEnergy g t z := by
  have eq := Shift.pathEnergy_shift (fun _ : Ω => l) (restore l g) t z
  rw [restore_eq l g h0] at eq
  rw [eq,pathEnergy,← lintegral_indicator measurableSet_Ioc,
    ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro r
  by_cases hl : (l : ℝ) < r
  · have hp := l.coe_nonneg.trans_lt hl
    simp [indicator,hl,hp]
  have hle : r.toNNReal ≤ l := Real.toNNReal_le_iff_le_coe.mpr (le_of_not_gt hl)
  have hz : spatialEnergy (restore l g) z r = 0 := by
    simp [spatialEnergy,restore,not_lt.mpr hle]
  simp [indicator,hz]

theorem restore_integrable (l : ℝ≥0) (h0 : ∀ z y, g 0 z y = 0)
    (ig : LocallySquareIntegrable P g) : LocallySquareIntegrable P (restore l g) := by
  intro t
  filter_upwards [ig t] with z hz
  have hn : pathEnergy (restore l g) (l+t) z ≠ ∞ := by rwa [restore_clock l g h0]
  exact ne_top_of_le_ne_top hn (pathEnergy_mono _ z le_add_self)

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
open Theory05.Walsh Theory05.Levy

/-- Linearity for the original continuous versions, on a single full
measure set for all times. No change of law or white noise. -/
theorem multiply (W : WhiteNoise P F) (pg : PredictableField F g)
    (ig : LocallySquareIntegrable P g) (b : ℝ) :
    ∃ (pp : PredictableField F (fun r z y => b * g r z y))
      (ii : LocallySquareIntegrable P (fun r z y => b * g r z y)),
      ∀ᵐ z ∂P, ∀ r, localIntegral W pp ii r z = b * localIntegral W pg ig r z := by
  let H : Fin 1 → Theory05.Walsh.Field Ω := fun _ => g
  let c : Fin 1 → ℝ := fun _ => b
  have hp : ∀ i, PredictableField F (H i) := fun _ => pg
  have hi : ∀ i, LocallySquareIntegrable P (H i) := fun _ => ig
  have eq : (fun r z y => b * g r z y) = mix H c := by
    funext r z y
    simp [mix,H,c]
  rw [eq]
  refine ⟨pred_mix hp c,local_mix hp hi c,?_⟩
  obtain ⟨τ,hτ,hg⟩ := common hp hi
  have fixed (t : ℝ≥0) :
      ∀ᵐ z ∂P, localIntegral W (pred_mix hp c) (local_mix hp hi c) t z =
        b * localIntegral W pg ig t z := by
    filter_upwards [hτ.tendsto_top,ae_all_iff.mpr fun n =>
      stopped_mix (scalar W) hp hi c (hτ.isStoppingTime n) (hg n) t] with z ht he
    obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
    have hw := he n
    rw [stoppedProcess_eq_of_le hn.le,stoppedProcess_eq_of_le hn.le] at hw
    simpa [project,Fin.sum_univ_succ,sample,c,H] using hw
  filter_upwards [ae_all_iff.mpr (fun n => fixed (denseSeq ℝ≥0 n))] with z hz
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer
    ((localIntegral_spec W (pred_mix hp c) (local_mix hp hi c)).1.1 z)
    (continuous_const.mul ((localIntegral_spec W pg ig).1.1 z)) (funext hz))

/-- The physical reading is an actual increment under W. The integrand
is fixed before any localizing level is chosen. -/
theorem translate {W : WhiteNoise P F} {I : ℝ≥0 → Ω → ℝ}
    (hr : WhiteRead45 (Shift.white W l) g I)
    (h0 : ∀ z y, g 0 z y = 0) :
    ∃ (pp : PredictableField F (fun r z y => Real.sqrt 2 * restore l g r z y))
      (ii : LocallySquareIntegrable P (fun r z y => Real.sqrt 2 * restore l g r z y)),
      ∀ᵐ z ∂P, ∀ r ≥ l, I (r-l) z =
        localIntegral W pp ii r z - localIntegral W pp ii l z := by
  obtain ⟨pg,ig,eq⟩ := hr
  have pred : PredictableField F (restore l g) := restore_pred pg
  have loc : LocallySquareIntegrable P (restore l g) :=
    restore_integrable l h0 ig
  let B := fun r z => Real.sqrt 2 * localIntegral W pred loc r z
  have ar : WhiteRead45 W (restore l g) B := ⟨pred,loc,rfl⟩
  have sr : WhiteRead45 (Shift.white W l) (Shift.shiftH (fun _ => l) (restore l g)) I := by
    rw [restore_eq l g h0]
    exact ⟨pg,ig,eq⟩
  obtain ⟨pp,ii,hscale⟩ := multiply W pred loc (Real.sqrt 2)
  refine ⟨pp,ii,?_⟩
  filter_upwards [white_relative45 ar sr,hscale] with z hz hm
  intro r h
  rw [hz (r-l),add_tsub_cancel_of_le h,hm r,hm l] <;> rfl

/-- Exactly the elapsed terminal, the moving physical tube and the
same W. No assumption about stopped integrals occurs in this input. -/
def Source (W : WhiteNoise P F) (l v : ℝ≥0) (B : ℝ≥0 → Set ℝ)
    (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ (g : ℝ≥0 → Ω → ℝ → ℝ) (I : ℝ≥0 → Ω → ℝ) (Z : Ω → ℝ),
    WhiteRead45 (Shift.white W l) g I ∧
    (∀ t z y, t ∉ Ioc 0 (v-l) → g t z y = 0) ∧
    (∀ t z y, y ∉ B (l+t) → g t z y = 0) ∧
    ∀ᵐ z ∂P, ∀ r, X r z = Z z + I (r-l) z

variable {q H a K C c h : ℝ}

theorem stopped {W : WhiteNoise P F} (e : FarPair.Label P F q H a K C c h)
    (hs : ∀ v ∈ Icc e.t 2, Source W e.t v e.J (e.X v)) :
    FarPair.OnWalsh e W := by
  intro v hv
  obtain ⟨g,I,Z,hi,time,space,reading⟩ := hs v hv
  let G := fun r z y => Real.sqrt 2 * restore e.t g r z y
  obtain ⟨pp,ii,hinc⟩ := translate hi (fun z y => time 0 z y (by simp))
  refine ⟨G,pp,?_,(ii v).mono fun _ hn => lt_top_iff_ne_top.mpr hn,?_,?_⟩
  · intro r z y hr
    by_cases lt : e.t < r
    · have out : r-e.t ∉ Ioc 0 (v-e.t) := by
        intro h
        apply hr
        refine ⟨lt,?_⟩
        have h' := (tsub_le_iff_right.mp h.2)
        rwa [tsub_add_cancel_of_le hv.1] at h'
      simp [G,restore,lt,time _ z y out]
    simp [G,restore,lt]
  · refine ae_of_all _ fun z ht hy => ?_
    have off : z.2.2 ∉ e.J (e.t+(z.1.toNNReal-e.t)) := by
      rwa [add_tsub_cancel_of_le ht.1.le]
    simp [zeroExtendField,G,restore,ht.1,space _ z.2.1 _ off]
  intro n _
  let U := localIntegral W pp ii
  refine ⟨stoppedProcess U (FarPair.τ G v n),
    ae_of_all _ (continuous_stopped_path _ (localIntegral_spec W pp ii).1.1),
    fun t => stopped_localIntegral_ae W pp ii (FarPair.hitTime pp v n)
      (FarPair.hit_mem pp v n) t,?_⟩
  filter_upwards [hinc,reading] with z hz read
  intro r hr le
  rw [stoppedProcess_eq_of_le (show (r : WithTop ℝ≥0) ≤ FarPair.τ G v n z
        from WithTop.coe_le_coe.mpr le),
    stoppedProcess_eq_of_le (show (e.t : WithTop ℝ≥0) ≤ FarPair.τ G v n z
        from WithTop.coe_le_coe.mpr (hr.1.trans le)),
    read r,read e.t,hz r hr.1,hz e.t le_rfl]
  unfold U
  ring

end SHEUnified.PairFive.Separate.Absolute
