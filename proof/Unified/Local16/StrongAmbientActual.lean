import Unified.Local16.StrongVisibilityActual
import Unified.Local16.StrongFusionActual

/- A realization on an arbitrary legal noise and filtration, without
assuming a solution on that space. Only the extension in StrongSeriesActual
has an auxiliary standard Borel coordinate. The completed old space
need not have any standard Borel presentation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance AmbientActual_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩


open SheTheorem
open SHEUnified.Group22.PathReader (leftDensity predictable time fromPath fromPath_measurable
  reader_rn samples_limit)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
variable {Ω Δ : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 l} {p : Δ → Ω}
    {δ : Stable.Index} {a γ : ℝ} {μ : State} {X : Ω → Cad}
    {Y : Paths.Process Δ} {u : Paths.Field Ω} {v : Paths.Field Δ}

open SHEClosed.Actual.Tight.Series (old enlarged)
open G23.JointLaw (whiteRecord white_meas WhiteData MarkedData WhiteLaw MarkedLaw cell)
open Group17.StableArray (fullArray fullArray_meas_filtered Sheet startQ stopQ)
variable [F.IsComplete P] [F.IsRightContinuous]

def onInput {E : Type*} (f : Reader E) (μ : State) (N : Ω → E) (w : Ω) := f (μ,N w)

set_option maxHeartbeats 1200000 in
theorem realize_white (W : WhiteNoise P F) (μ : State) {b : Fixed 2}
    (h : RootAux.Admissible 2 γ)
    {ρ : Measure WhiteData} {K : Laws WhiteData} [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f) :
    let X := track (onInput f μ (whiteRecord W))
    WhitePath W b.scheme γ μ X (leftDensity X) := by
  let M : Unit → State := fun _ => μ
  obtain ⟨L,hL,V,Y,v,mp,ha,he,hy,_⟩ := white_series_above M W b.scheme h.power h.sub
  let Z := onInput f μ (whiteRecord W)
  have mz : Measurable Z := hf.measurable.comp (measurable_const.prodMk (white_meas W))
  have hd := reflects_fst L mp
  have hn : ∀ A, (fun w => W.value A (old L w)) =ᵐ[enlarged L] V.value A :=
    fun A => EventuallyEq.of_eq (he A).symm
  have hn' : whiteRecord W ∘ old L =ᵐ[enlarged L] whiteRecord V := by
    filter_upwards with w
    funext i
    exact congrArg (Real.sqrt 2 * ·)
      (congrFun (he ((cell i).rectangle (startQ i.val) (stopQ i.val))).symm w)
  have hw := (white_original (b:=b) (hy ()) hf).2
  have eq : ∀ᵐ w ∂enlarged L, ∀ t, (Z (old L w)).val t = Y () t w := by
    filter_upwards [hn',hw] with w h₁ h₂ t
    change whiteRecord W (old L w) = _ at h₁
    change (f (μ,whiteRecord W (old L w))).val t = _
    rw [h₁]
    exact h₂ t
  exact white_descend (W:=W) (V:=V) (b:=b) mp hd
    (fun t => Measurable.of_comap_le (ha t)) hn mz
    (white_base_adapted (W:=W) (V:=V) (b:=b) hd hn (hy ()) eq) (hy ()) eq

set_option maxHeartbeats 1200000 in
theorem realize_marked (D : Stable.MarkedPRM δ P F) (μ : State) {b : Fixed δ.val}
    (h : RootAux.Admissible δ.val γ)
    {ρ : Measure MarkedData} {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f) :
    let X := track (onInput f μ (fullArray D .all))
    MarkedPath D b.scheme γ μ X (leftDensity X) := by
  let M : Unit → State := fun _ => μ
  obtain ⟨L,hL,J,Y,v,mp,ha,_,he,hy,_⟩ := marked_series_above M D b.scheme h.power h.sub
  let Z := onInput f μ (fullArray D .all)
  have mz : Measurable Z := hf.measurable.comp
    (measurable_const.prodMk (fullArray_meas_filtered D .all))
  have hd := reflects_fst L mp
  have hn : ∀ A, (fun w => D.count A (old L w)) =ᵐ[enlarged L] J.count A :=
    fun A => EventuallyEq.of_eq (he A).symm
  have hn' := marked_array_pull (D:=D) (J:=J) mp (fun t => Measurable.of_comap_le (ha t)) hn
  have hw := (marked_original_map (b:=b) (hy ()) hf).2
  have eq : ∀ᵐ w ∂enlarged L, ∀ t, (Z (old L w)).val t = Y () t w := by
    filter_upwards [hn',hw] with w h₁ h₂ t
    change fullArray D .all (old L w) = _ at h₁
    change (f (μ,fullArray D .all (old L w))).val t = _
    rw [h₁]
    exact h₂ t
  exact marked_descend (D:=D) (J:=J) (b:=b) mp hd
    (fun t => Measurable.of_comap_le (ha t)) hn mz
    (marked_base_adapted (D:=D) (J:=J) (b:=b) hd hn (hy ()) eq) (hy ()) eq

end Unified.Local16.Strong

#check @Unified.Local16.Strong.realize_white
#print axioms Unified.Local16.Strong.realize_white
#check @Unified.Local16.Strong.realize_marked
#print axioms Unified.Local16.Strong.realize_marked
