import L13Solution

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology OrderChain.Stability
namespace OrderChain.Innovations
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv
open OrderChain.Rank (H act)
open OrderChain.Smooth (Frame)
open OrderChain.Discrete (Mesh)
open OrderChain.Propagation (Simple Criterion residual)
open OrderChain.Spatial (steps additions heat heat_contract source)
open OrderChain.Refinement (Time Ito innovation fixed freeze single)
open Unified.LinearInputs16.Unique
set_option maxHeartbeats 750000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {W : SheTheorem.WhiteNoise P F} {q : Mesh P} {R : Frame}
   {A A' : Unified.Theory10.Heat} {Q : Unified.LinearInputs16.Rows A}
   {Q' : Unified.LinearInputs16.Rows A'} {hd : KernelDom Q} {hd' : KernelDom Q'}
   {g f : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H} {b : ℝ≥0 → Ω → ℝ → ℝ}


variable {T : ℝ≥0} {L : ℝ} {D : Set ℝ}


variable {t : ℝ≥0}

lemma Solution.shorter (u : Solution R W T hd g b X) (ht : t ≤ T) :
    Solution R W t hd g b X := by
  refine ⟨fun s hs => u.adapted _ (hs.trans ht), fun s hs => u.mem _ (hs.trans ht),?_,?_,
    fun s r hs hr => u.increment _ _ hs (hr.trans ht)⟩
  · obtain ⟨x,hx,hc⟩ := u.continuous
    exact ⟨x,fun s hs => hx s (hs.trans ht),hc.mono (Icc_subset_Icc_right ht)⟩
  filter_upwards [u.density] with ω hw
  exact ⟨hw.1,hw.2.mono_measure (Measure.restrict_mono_set _
    (Ioc_subset_Ioc le_rfl (NNReal.coe_le_coe.mpr ht)))⟩

theorem at_time (hb : Multiplier F D b L) (u : Solution R W T hd g b X)
    (v : Solution R W T hd' f b Y) (dx : Diagonal hd) (dy : Diagonal hd')
    (ho : Spatial.domination Q Q') (hstart : ∀ᵐ ω ∂P, 0 ≤ X 0 ω ∧ X 0 ω ≤ Y 0 ω)
    (hle : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r ∧ g ω r ≤ f ω r)
    (ht : t ≤ T) : ∀ᵐ ω ∂P, 0 ≤ X t ω ∧ X t ω ≤ Y t ω := by
  refine comparison hb (u.shorter ht) (v.shorter ht) dx dy ho hstart ?_
  filter_upwards [hle] with ω hw
  exact ae_mono (Measure.restrict_mono_set _
    (Ioc_subset_Ioc le_rfl (NNReal.coe_le_coe.mpr ht))) hw

structure Layer (R : Frame) (W : SheTheorem.WhiteNoise P F) (T : ℝ≥0)
    (hd : KernelDom Q) (b : ScalarField Ω) where
  field : ℝ≥0 → Ω → H
  forcing : Ω → ℝ → H
  eqn : Solution R W T hd forcing b field

structure InitialSource (U : Layer R W T hd b) (V : Layer R W T hd' b) : Prop where
  starts : ∀ᵐ ω ∂P, 0 ≤ U.field 0 ω ∧ U.field 0 ω ≤ V.field 0 ω
  sources : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
    0 ≤ U.forcing ω r ∧ U.forcing ω r ≤ V.forcing ω r

variable {U : ℕ → Layer R W T hd b} {V : ℕ → Layer R W T hd' b}

theorem local_time (hb : Multiplier F D b L) (dx : Diagonal hd) (dy : Diagonal hd')
    (ho : Spatial.domination Q Q') (huv : ∀ k, InitialSource (U k) (V k))
    {x y : Ω → H} (ht : t ≤ T)
    (hx : TendstoInMeasure P (fun k => (U k).field t) atTop x)
    (hy : TendstoInMeasure P (fun k => (V k).field t) atTop y) :
    ∀ᵐ ω ∂P, 0 ≤ x ω ∧ x ω ≤ y ω := by
  apply Rank.limit_order hx hy
  filter_upwards [ae_all_iff.mpr fun k => at_time hb (U k).eqn (V k).eqn dx dy ho
    (huv k).starts (huv k).sources ht] with ω h
  exact Eventually.of_forall h

def identifies (U : ℕ → Layer R W T hd b) (v : ScalarField Ω) (t : ℝ≥0) :=
  ∃ x : Ω → H, (∀ᵐ ω ∂P, ⇑(x ω) =ᵐ[volume] v t ω) ∧
    TendstoInMeasure P (fun k => (U k).field t) atTop x

theorem local_space_time (hb : Multiplier F D b L) (dx : Diagonal hd) (dy : Diagonal hd')
    (ho : Spatial.domination Q Q') (huv : ∀ k, InitialSource (U k) (V k))
    {v w : ScalarField Ω} (hv : PredictableField F v) (hw : PredictableField F w)
    (hx : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), identifies U v r.toNNReal)
    (hy : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), identifies V w r.toNNReal) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice v ω p ∧ slice v ω p ≤ slice w ω p := by
  apply Observations.exchange hv hw
  filter_upwards [hx,hy,ae_restrict_mem measurableSet_Ioc] with r hr hs ht
  obtain ⟨x,h₁,h₂⟩ := hr
  obtain ⟨y,h₃,h₄⟩ := hs
  have hle : r.toNNReal ≤ T := (Real.toNNReal_mono ht.2).trans Real.toNNReal_coe.le
  filter_upwards [h₁,h₃,local_time hb dx dy ho huv hle h₂ h₄] with ω he hf hg
  filter_upwards [he,hf,(Lp.coeFn_nonneg _).mpr hg.1,(Lp.coeFn_le _ _).mpr hg.2] with z ha hb hc hd
  rw [← ha,← hb]
  exact ⟨hc,hd⟩

end OrderChain.Innovations
#check OrderChain.Innovations.local_time
#check OrderChain.Innovations.local_space_time
#print axioms OrderChain.Innovations.at_time
#print axioms OrderChain.Innovations.local_time
#print axioms OrderChain.Innovations.local_space_time
