import Unified.DotTakeover.B31.HistoryLaw

/-! Borel events of a càdlàg path factor through its track. Driver
events are compared individually on a fixed family of fibres. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight MeasurableSpace TopologicalSpace
namespace Decode


abbrev Trajectory := ℝ≥0 → FiniteMeasure ℝ
abbrev Full (U : Type*) := Trajectory × Space × U
abbrev AllWhite := NoiseSet → ℝ
abbrev AllMarks (α : Stable.Index) :=
  Measure Stable.Point × (Stable.Window α → ℕ)

variable {Ω Δ B E U : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Δ]
    [MeasurableSpace B] [MeasurableSpace E] [MeasurableSpace U]
    {P : Measure Ω} {F : Filtration ℝ≥0 m} {Q : Measure Δ} {G : Filtration ℝ≥0 l}
    {X : Paths.Process Ω} {v : Paths.Field Ω} {ξ : Ω → FiniteMeasure ℝ} {a : ℝ}

def full (X : Paths.Process Ω) (v : Paths.Field Ω) (N : Ω → U) (ω : Ω) : Full U :=
  (fun t => X t ω,path v ω,N ω)

theorem meas_full [F.IsComplete P] (h : Shift.RandomPaths P F a ξ X v)
    (hl : LocalField P v) {N : Ω → U} (hn : Measurable N) : Measurable (full X v N) :=
  (measurable_pi_iff.mpr fun t => (h.adapted t).mono (F.le _) le_rfl).prodMk
    ((path_meas h.predictable (limit_rep h.predictable hl)).prodMk hn)

theorem path_event {A : Set Trajectory} (hA : MeasurableSet A) :
    ∃ T : Set Couple.Track, MeasurableSet T ∧
      ∀ p : Trajectory, IsCadlag p → (p ∈ A ↔ Couple.encodePath p ∈ T) := by
  let C := {p : Trajectory // IsCadlag p}
  let k := fun p : C => p.val
  let r := fun p : C => Couple.encodePath p.val
  letI : MeasurableSpace C := MeasurableSpace.comap r inferInstance
  have hm : Measurable k :=
    Couple.measurable_of_track (fun p => p.property) (Measurable.of_comap_le le_rfl)
  obtain ⟨T,hT,he⟩ := measurableSet_comap.mp (hm hA)
  refine ⟨T,hT,fun p hp => ?_⟩
  exact (Set.ext_iff.mp he ⟨p,hp⟩).symm

def Represents (P : Measure Ω) (Y : Ω → Full U) (R : Ω → Space × E) : Prop :=
  ∀ᵐ ω ∂P, IsCadlag (Y ω).1 ∧ track (R ω).1 = Couple.encodePath (Y ω).1 ∧
    (Y ω).2.1 = (R ω).1

theorem represents_full (h : Shift.RandomPaths P F a ξ X v) (hl : LocalField P v)
    (N : Ω → U) (c : Ω → E) :
    Represents P (full X v N) (fun ω => (path v ω,c ω)) := by
  filter_upwards [h.cadlag,track_recovered h (limit_rep h.predictable hl)] with ω hw he
  exact ⟨hw,he,rfl⟩

theorem path_transfer {Y : Ω → Full U} {R : Ω → Space × E}
    (h : Represents P Y R) {A : Set Trajectory} {T : Set Couple.Track}
    (he : ∀ p : Trajectory, IsCadlag p → (p ∈ A ↔ Couple.encodePath p ∈ T)) :
    Y ⁻¹' (Prod.fst ⁻¹' A) =ᵐ[P] R ⁻¹' ((track ∘ Prod.fst) ⁻¹' T) := by
  filter_upwards [h] with ω hw
  change (Y ω).1 ∈ A ↔ track (R ω).1 ∈ T
  rw [hw.2.1]
  exact he _ hw.1

theorem density_transfer {Y : Ω → Full U} {R : Ω → Space × E}
    (h : Represents P Y R) (A : Set Space) :
    Y ⁻¹' ((Prod.fst ∘ Prod.snd) ⁻¹' A) =ᵐ[P] R ⁻¹' (Prod.fst ⁻¹' A) := by
  filter_upwards [h] with ω hw
  change (Y ω).2.1 ∈ A ↔ (R ω).1 ∈ A
  rw [hw.2.2]

theorem compare_full {S : Set B} {Λ : ↥S → Type*} [m' : ∀ i, MeasurableSpace (Λ i)]
    {M : ∀ i, Measure (Λ i)} {Y : Ω → Full U} {R : Ω → Space × E}
    {Y' : ∀ i, Λ i → Full U} {R' : ∀ i, Λ i → Space × E}
    (h : Represents P Y R) (h' : ∀ i, Represents (M i) (Y' i) (R' i))
    (hd : ∀ A : Set U, MeasurableSet A →
      ∃ T : Set E, MeasurableSet T ∧
        (fun ω => (Y ω).2.2) ⁻¹' A =ᵐ[P] (fun ω => (R ω).2) ⁻¹' T ∧
        ∀ i, (fun z => (Y' i z).2.2) ⁻¹' A =ᵐ[M i] (fun z => (R' i z).2) ⁻¹' T) :
    (inferInstance : MeasurableSpace (Full U)) ≤ compared P Y R M Y' R' := by
  let H := compared P Y R M Y' R'
  have hp : Measurable[H] (Prod.fst : Full U → Trajectory) := by
    intro A hA
    obtain ⟨T,hT,he⟩ := path_event hA
    exact ⟨_,hT.preimage (meas_track.comp measurable_fst),path_transfer h he,
      fun i => path_transfer (h' i) he⟩
  have hx : Measurable[H] (fun z : Full U => z.2.1) :=
    fun A hA => ⟨_,hA.preimage measurable_fst,density_transfer h A,
      fun i => density_transfer (h' i) A⟩
  have hn : Measurable[H] (fun z : Full U => z.2.2) := by
    intro A hA
    obtain ⟨T,hT,he,he'⟩ := hd A hA
    exact ⟨_,hT.preimage measurable_snd,he,he'⟩
  exact fun _ hA => (hp.prodMk (hx.prodMk hn)) hA

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (W : WhiteNoise P F)
    (V : WhiteNoise Q G) {α : Stable.Index} (D : Stable.MarkedPRM α P F)

def allWhite (W : WhiteNoise P F) (ω : Ω) : AllWhite := fun A => W.value A ω
theorem meas_allWhite : Measurable (allWhite W) := measurable_pi_iff.mpr W.measurable

def allMarks (D : Stable.MarkedPRM α P F) (ω : Ω) : AllMarks α :=
  (D.N ω,fun A => D.count A ω)

theorem meas_allMarks : Measurable (allMarks D) :=
  (Measure.measurable_of_measurable_coe D.N (fun S hS => D.eval S hS)).prodMk
    (measurable_pi_iff.mpr D.measurable)

theorem marks_event {A : Set (AllMarks α)} (hA : MeasurableSet A) :
    ∃ T : Set (Couple.JumpIndex → ℝ), MeasurableSet T ∧
      allMarks D ⁻¹' A =ᵐ[P] Couple.jumpCode D ⁻¹' T := by
  have hm : Measurable[Couple.augment P (Couple.JumpBoxes.data D)] (allMarks D) := by
    let H := Couple.augment P (Couple.JumpBoxes.data D)
    letI : MeasurableSpace Ω := m
    have hN : Measurable[H] D.N :=
      @Measure.measurable_of_measurable_coe Stable.Point Ω _ H D.N
        (fun _ hs => Couple.JumpBoxes.meas_eval D hs)
    have hC : Measurable[H] (fun ω A => D.count A ω) :=
      (@measurable_pi_iff Ω (Stable.Window α) (fun _ => ℕ) H _ _).mpr
        (Couple.JumpBoxes.meas_count D)
    exact hN.prodMk hC
  obtain ⟨_,⟨T,hT,rfl⟩,he⟩ := hm hA
  exact ⟨T,hT,he⟩

def extractWhite (y : AllWhite) : WhiteData := fun i => y (Couple.whiteRect i)
theorem meas_extractWhite : Measurable extractWhite :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem white_event {d : ArrayR → WhiteData}
    (he : d ∘ Limit.white W =ᵐ[P] Couple.whiteCode W)
    {A : Set AllWhite} (hA : MeasurableSet A) :
    ∃ T : Set WhiteData, MeasurableSet T ∧
      allWhite W ⁻¹' A =ᵐ[P] (d ∘ Limit.white W) ⁻¹' T ∧
      (∀ᵐ y ∂P.map (allWhite W), y ∈ A ↔ extractWhite y ∈ T) := by
  have h : Measurable[Couple.whiteInput W] (allWhite W) :=
    (@measurable_pi_iff Ω NoiseSet (fun _ => ℝ) (Couple.whiteInput W) _ _).mpr (Couple.whiteInput_value W)
  obtain ⟨_,⟨T,hT,rfl⟩,hw⟩ := Couple.whiteCode_complete W _ (h hA)
  refine ⟨T,hT,hw.trans (he.symm.preimage T),?_⟩
  exact (ae_map_iff (μ := P) (p := fun y : AllWhite => y ∈ A ↔ extractWhite y ∈ T)
    (meas_allWhite W).aemeasurable (hA.iff (hT.preimage meas_extractWhite))).mpr hw

theorem white_event_transfer {d : ArrayR → WhiteData} (hd : Measurable d)
    (he : d ∘ Limit.white W =ᵐ[P] Couple.whiteCode W)
    {A : Set AllWhite} {T : Set WhiteData} (hA : MeasurableSet A) (hT : MeasurableSet T)
    (hw : ∀ᵐ y ∂P.map (allWhite W), y ∈ A ↔ extractWhite y ∈ T) :
    allWhite V ⁻¹' A =ᵐ[Q] (d ∘ Limit.white V) ⁻¹' T := by
  have hv : P.map (allWhite W) = Q.map (allWhite V) := Couple.white_array_law W V id
  rw [hv] at hw
  have h' := (ae_map_iff (μ := Q) (p := fun y : AllWhite => y ∈ A ↔ extractWhite y ∈ T)
    (meas_allWhite V).aemeasurable (hA.iff (hT.preimage meas_extractWhite))).mp hw
  have h'' : allWhite V ⁻¹' A =ᵐ[Q] Couple.whiteCode V ⁻¹' T := by
    filter_upwards [h'] with w hw
    exact hw
  exact h''.trans ((code_transport W V hd he).symm.preimage T)

end Decode
end SHEUnified.Group11.Fibre
