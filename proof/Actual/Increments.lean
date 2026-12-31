import Actual.Construction
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open SheTheorem Stable
open scoped CompactlySupported

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {α : Index} {k : ℕ}

def address : Record := fun m c => Encodable.encode (m,c)

def coordinates (g : ℕ → Node → Ω → ℝ) (ω : Ω) (i : ℕ) :=
  match Encodable.decode (α:=ℕ × Node) i with
  | none => 0
  | some (m,c) => if 2 ≤ c.1 then g m c ω else 0

omit mΩ in
theorem coordinate_at (g : ℕ → Node → Ω → ℝ) (ω : Ω) {c : Node} (hc : 2 ≤ c.1) (m : ℕ) :
    coordinates g ω (address m c) = g m c ω := by
  simp only [coordinates,address,Encodable.encodek,ite_eq_left hc]

def raw (B : MarkedPRM α P F) (L : Layer α k) :=
  coordinates (trace (Driven.observed B L) (select L (intensity α)))

theorem raw_record (B : MarkedPRM α P F) (L : Layer α k) :
    Recorded P address (raw B L) (Driven.observed B L) (select L (intensity α)) :=
  fun m _ hc => ae_of_all _ fun ω => (coordinate_at _ ω hc m).symm

def white (W : WhiteNoise P F) :=
  coordinates (fun m c ω => Real.sqrt 2 * W.value ((cell m c).rectangle (start m c) (stop m c)) ω)

theorem white_record (W : WhiteNoise P F) : WhiteRecord W address (white W) :=
  fun m _ hc => ae_of_all _ fun ω => by rw [white,coordinate_at _ ω hc]

variable [F.IsComplete P] [F.IsRightContinuous] (D : MarkedPRM α P F)

theorem stable_rect (m : ℕ) (c : Node) (hc : 2 ≤ c.1) :
    ∃ I, Compensated D (atom positive m c (fun _ => 1)) I := by
  let H := fun (_ : Ω) (s : ℝ≥0) (y : ℝ) => (tile m c).indicator (fun _ => (1:ℝ)) (s,y)
  have hh : MarkedPredictable F (atom positive m c (fun _ => (1:ℝ))) :=
    atom_pred hc measurable_const (measurable_id.max measurable_const)
  suffices he : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, (∫⁻ s in Ioc 0 T, ∫⁻ y, ‖H ω s y‖ₑ ^ α.val
      ∂volume ∂((volume : Measure ℝ).comap NNReal.toReal)) < ∞ by
    obtain ⟨I,hI,_⟩ := (D.amplitude_iff H hh).mpr he
    exact ⟨I,hI⟩
  intro T
  filter_upwards with ω
  rw [← Clock.time_comap T (fun r => ∫⁻ y, ‖(tile m c).indicator (fun _ => (1:ℝ)) (r,y)‖ₑ^α.val)]
  let S := Ioc (edge m c.2) (edge m (c.2+1))
  have hS : volume S ≠ ∞ := by simp [S,Real.volume_Ioc]
  have ha := zero_lt_one.trans α.property.1
  apply lt_of_le_of_lt (b:=∫⁻ _s in Ioc (0:ℝ) (T:ℝ), volume S)
  · apply lintegral_mono
    intro r
    dsimp only
    rw [← setLIntegral_one (μ:=volume) (s:=S),← lintegral_indicator (show MeasurableSet S from measurableSet_Ioc)]
    apply lintegral_mono
    intro y
    by_cases h : (r,y) ∈ tile m c
    · simp [h,indicator_of_mem (show y ∈ S from h.2)]
    simp [h,ENNReal.zero_rpow_of_pos ha]
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hS) (by simp [Real.volume_Ioc])

def stable (ω : Ω) := coordinates (fun m c ω =>
    if hc : 2 ≤ c.1 then (stable_rect D m c hc).choose (stop m c) ω else 0) ω

theorem stable_record : StableRecord D address (stable D) := by
  intro m c hc
  refine ⟨_,(stable_rect D m c hc).choose_spec,ae_of_all _ fun ω => ?_⟩
  rw [stable,coordinate_at _ ω hc,dite_eq_left hc]

end SHEClosed.Actual.Limit
