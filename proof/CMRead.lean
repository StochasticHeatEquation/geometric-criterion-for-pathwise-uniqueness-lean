import CMWhite
import Unified.CoupleWhite
import Unified.CoupleWhiteCode

/-! Reading the canonical experiment from a given ordinary white noise and
its independent time-zero data. The read is measure preserving before
translation, and the pullback of the completed history is adapted. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
namespace DotCM
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

namespace Canon
variable {E : Type*} [n : MeasurableSpace E]
  (W : WhiteNoise P F) (ν : Measure E) [IsProbabilityMeasure ν]

variable {g : Ω → E} [F.IsComplete P] [F.IsRightContinuous]

def readInput (g : Ω → E) (ω : Ω) : Sample W ν := (totalWhite W ω,g ω)

theorem input_mp (hg : Measurable[F 0] g) (hl : P.map g = ν)
    (hi : IndepFun (totalWhite W) g P) :
    MeasurePreserving (readInput W ν g) P (law W ν) := by
  let r := fun ω => (totalWhite W ω,g ω)
  have hm := hg.mono (F.le 0) le_rfl
  have hr : MeasurePreserving r P (base W ν) := by
    refine ⟨(total_meas W).prodMk hm,?_⟩
    rw [base,← hl]
    exact (indepFun_iff_map_prod_eq_prod_map_map (total_meas W).aemeasurable hm.aemeasurable).mp hi
  have ha : Measurable (readInput W ν g) := by
    intro s hs
    have h' : NullMeasurableSet (rawSet W ν s) (base W ν) := hs
    haveI : P.IsComplete := Filtration.IsComplete.isComplete_measure F
    exact (h'.preimage hr.quasiMeasurePreserving).measurable_of_complete
  refine ⟨ha,?_⟩
  ext s hs
  rw [Measure.map_apply ha hs]
  have h' : NullMeasurableSet (rawSet W ν s) (base W ν) := hs
  change P (r ⁻¹' rawSet W ν s) = base W ν (rawSet W ν s)
  rw [← hr.map_eq] at h' ⊢
  exact (Measure.map_apply₀ hr.measurable.aemeasurable h').symm

theorem input_at (hg : Measurable[F 0] g) (hl : P.map g = ν)
    (hi : IndepFun (totalWhite W) g P) (t : ℝ≥0) :
    @Measurable _ _ (F t) (history W ν t) (readInput W ν g) := by
  have hp := input_mp W ν hg hl hi
  have ha (s : ℝ≥0) : @Measurable _ _ (F s) (raw W ν s) (readInput W ν g) := by
    apply measurable_iff_comap_le.mpr
    change MeasurableSpace.comap (readInput W ν g)
      (MeasurableSpace.comap (start W ν) n ⊔
       ⨆ A : Past s, MeasurableSpace.comap (noise W ν A.val) inferInstance) ≤ F s
    rw [MeasurableSpace.comap_sup,MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    exact sup_le (hg.mono (F.mono bot_le) le_rfl).comap_le
      (iSup_le fun A => (W.past s A.val A.property).comap_le)
  intro B hB
  apply @Filtration.IsRightContinuous.RC _ _ _ _ F _ t
  rw [Filtration.rightCont_eq]
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro s
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro hts
  have he : history W ν t ≤ aug (law W ν) (raw W ν s) := by
    unfold history usual
    rw [Filtration.rightCont_eq]
    exact iInf_le_of_le s (iInf_le_of_le hts le_rfl)
  obtain ⟨A,hA,e⟩ := he _ hB
  exact (aug_filter (P:=P) F s) _
    ⟨_,ha s hA,hp.quasiMeasurePreserving.preimage_ae_eq e⟩

def readPlus (g : Ω → E) (φ : PlaneL) := T W ν φ ∘ readInput W ν g

theorem readPlus_qmp (hg : Measurable[F 0] g) (hl : P.map g = ν)
    (hi : IndepFun (totalWhite W) g P) (φ : PlaneL) :
    QuasiMeasurePreserving (readPlus W ν g φ) P (law W ν) :=
  (qmp_T W ν φ).comp (input_mp W ν hg hl hi).quasiMeasurePreserving

theorem readPlus_at (hg : Measurable[F 0] g) (hl : P.map g = ν)
    (hi : IndepFun (totalWhite W) g P) (φ : PlaneL) (t : ℝ≥0) :
    @Measurable _ _ (F t) (history W ν t) (readPlus W ν g φ) :=
  (past_T W ν φ t).comp (input_at W ν hg hl hi t)

theorem shift_pull {Δ : Type*} [d : MeasurableSpace Δ] {Q : Measure Δ}
    [IsProbabilityMeasure Q] {J : Filtration ℝ≥0 d} [J.IsComplete Q] [J.IsRightContinuous]
    (V : WhiteNoise Q J) {r : Ω → Δ} (hp : MeasurePreserving r P Q)
    (ht : ∀ t, @Measurable Ω Δ (F t) (J t) r) (h3 : ∀ A, (fun ω => V.value A (r ω)) =ᵐ[P] W.value A)
    {τ : Δ → Δ} (hτ : Measurable τ) (hq : QuasiMeasurePreserving τ Q Q)
    (ha : ∀ t, @Measurable Δ Δ (J t) (J t) τ) (φ : PlaneL)
    (he : ∀ A x, V.value A (τ x) = V.value A x + ⟪ind A,φ⟫)
    {H : ℝ≥0 → Δ → ℝ → ℝ} (h : PredictableField J H) (hL : LocallySquareIntegrable Q H) :
    ∃ (k : PredictableField F (fun t ω => H t (τ (r ω))))
      (l : LocallySquareIntegrable P (fun t ω => H t (τ (r ω)))),
      ∀ᵐ ω ∂P, ∀ t, localIntegral V h hL t (τ (r ω)) =
        localIntegral W k l t ω + directionIntegral φ (fun t ω => H t (τ (r ω))) ω t := by
  have h1 : PredictableField J (fun t x => H t (τ x)) := Unified.Couple.white_pred ha h
  have h2 : LocallySquareIntegrable Q (fun t x => H t (τ x)) := shift_local hq hL
  have hx := local_shift V hτ hq ha he h hL
  dsimp only [SHEClosed.Actual.Inclusion.realField] at hx
  have h4 := Unified.Couple.walsh_lift (W:=V) (V:=W) hp ht h3 h1 h2
  have k := Unified.Couple.white_pred (H:=fun t x => H t (τ x)) ht h1
  have l := Unified.Couple.white_local (H:=fun t x => H t (τ x)) hp h2
  refine ⟨k,l,?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae hx,h4] with ω hω hω' t
  rw [hω t,hω' t]
  rfl

theorem readPlus_integral (hg : Measurable[F 0] g) (hl : P.map g = ν)
    (hi : IndepFun (totalWhite W) g P) (φ : PlaneL)
    {H : ℝ≥0 → Sample W ν → ℝ → ℝ}
    (h : PredictableField (history W ν) H) (hL : LocallySquareIntegrable (law W ν) H) :
    let R := readPlus W ν g φ
    let K := fun t ω => H t (R ω)
    ∃ (k : PredictableField F K) (l : LocallySquareIntegrable P K),
      ∀ᵐ ω ∂P, ∀ t, localIntegral (driver W ν) h hL t (R ω) =
        localIntegral W k l t ω + directionIntegral φ K ω t := by
  have hp := input_mp W ν hg hl hi
  have ht := input_at W ν hg hl hi
  have he (A : NoiseSet) (ω : Sample W ν) :
      (driver W ν).value A (T W ν φ ω) = (driver W ν).value A ω + ⟪ind A,φ⟫ := rfl
  have h3 (A : NoiseSet) :
      (fun ω => (driver W ν).value A (readInput W ν g ω)) =ᵐ[P] W.value A := EventuallyEq.rfl
  exact shift_pull W (driver W ν) hp ht h3 (measurable_T W ν φ) (qmp_T W ν φ)
    (past_T W ν φ) φ he h hL

end Canon
end DotCM

#print axioms DotCM.Canon.input_mp
#print axioms DotCM.Canon.input_at
#print axioms DotCM.Canon.readPlus_integral
