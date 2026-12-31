import Unified.Local16.AncestorsProof14

/-!
Original sampling convention for ancestors-proof.
Apply the exact author theorem after truncating only a finite initial segment
of the mass sequence. One and the same reader represents any two solutions
with the same input, so the physical observation can be transported from
a reference pair to probability spaces in every universe.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
open Exterior
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEUnified.Group22.PathReader (leftDensity)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
universe w

def reviewedSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Paths.Process Ω) (N : ℕ) (t : ℝ≥0) (M y L k C₃ : ℝ) :=
  ∑ i ∈ lateExact N, (h i)^(-(k+1/2)) * physicalAncestorObs P X Y t M y L k C₃ i

theorem common_read {Ω : Type*} [ms : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
    {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
    {ρ : Measure E} [IsProbabilityMeasure ρ] {f : Reader E}
    {α γ : ℝ} {d : ClockRoot.Driver P F α} {b : Fixed α}
    {lo hi : FM} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    (hX : SchemePath d b.scheme γ hi X u) (hY : SchemePath d b.scheme γ lo Y v)
    (hlo : lo.toMeasure ≤ hi.toMeasure)
    {record : Ω → E} (hf : Measurable f) (mp : MeasurePreserving record P ρ)
    (hx : ∀ᵐ w ∂P, ∀ t, readState f hi t (record w) = X t w)
    (hy : ∀ᵐ w ∂P, ∀ t, readState f lo t (record w) = Y t w)
    (N : ℕ) (t : ℝ≥0) (ht : t ≤ 2) (M y L k C₃ : ℝ) (hM : 0 < M) :
    reviewedSum P X Y N t M y L k C₃ =
    ∑ i ∈ lateExact N, (h i)^(-(k+1/2)) * ancestorObs ρ f (lo,hi) t M y L k C₃ i := by
  have ord := pathwise_order (d:=d) (b:=b) hY hX hlo
  have ax := (Unified.TerminalInterval.weak_data (d:=d) (b:=b.scheme) hX).adapted
  have ay := (Unified.TerminalInterval.weak_data (d:=d) (b:=b.scheme) hY).adapted
  exact Finset.sum_congr rfl fun i _ => congrArg ((h i)^(-(k+1/2)) * ·)
    (ancestorObs_physical hf (lo,hi) t ht hM y L k C₃ i hX hY ax ay mp hx hy ord).symm

theorem all_spaces {α γ : ℝ} (A : RootAux.Admissible α γ) {b : Fixed α}
    {lo hi : FM} (hlo : lo.toMeasure ≤ hi.toMeasure)
    {N : ℕ} {t : ℝ≥0} (ht : t ≤ 2) {M y L k C₃ a : ℝ} (hM : 0 < M)
    (small : ∀ {Ω : Type} [ms : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
      {d : ClockRoot.Driver P F α} {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
      SchemePath d b.scheme γ hi X u → SchemePath d b.scheme γ lo Y v →
      a ≤ reviewedSum P X Y N t M y L k C₃)
    {Ω : Type w} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
    {d : ClockRoot.Driver P F α} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    (hX : SchemePath d b.scheme γ hi X u) (hY : SchemePath d b.scheme γ lo Y v) :
    a ≤ reviewedSum P X Y N t M y L k C₃ := by
  cases d with
  | white W =>
    obtain ⟨ρ,hρ,K,hK,f,hf,_⟩ := white_on_every_input.{0} b A
    let _ := hρ
    let _ := hK
    obtain ⟨S,_,W',Y',v',y'⟩ := white_source b A lo
    have x' := realize_white W' hi A hf
    have hh := small (d:=.white W') x' y'
    obtain ⟨mp,hx⟩ := white_original (b:=b) hX hf
    obtain ⟨_,hy⟩ := white_original (b:=b) hY hf
    obtain ⟨mp',hx'⟩ := white_original (b:=b) x' hf
    obtain ⟨_,hy'⟩ := white_original (b:=b) y' hf
    rw [common_read (d:=.white W) (b:=b) hX hY hlo hf.measurable mp hx hy N t ht M y L k C₃ hM]
    rwa [common_read (d:=.white W') (b:=b) x' y' hlo hf.measurable mp' hx' hy' N t ht M y L k C₃ hM] at hh
  | marked D =>
    obtain ⟨ρ,hρ,K,hK,f,hf,_⟩ := marked_on_every_input.{0} _ b A
    let _ := hρ
    let _ := hK
    obtain ⟨S,_,D',Y',v',y'⟩ := marked_source _ b A lo
    have x' := realize_marked D' hi A hf
    have hh := small (d:=.marked D') x' y'
    obtain ⟨mp,hx⟩ := marked_original_map (b:=b) hX hf
    obtain ⟨_,hy⟩ := marked_original_map (b:=b) hY hf
    obtain ⟨mp',hx'⟩ := marked_original_map (b:=b) x' hf
    obtain ⟨_,hy'⟩ := marked_original_map (b:=b) y' hf
    rw [common_read (d:=.marked D) (b:=b) hX hY hlo hf.measurable mp hx hy N t ht M y L k C₃ hM]
    rwa [common_read (d:=.marked D') (b:=b) x' y' hlo hf.measurable mp' hx' hy' N t ht M y L k C₃ hM] at hh

theorem sample_indices (N : ℕ) :
    (Finset.range (N+1)).filter (fun i : ℕ => (N:ℝ)/2 ≤ (i:ℝ)) = lateExact N := by
  ext i
  rw [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,lateExact_mem]
  exact and_comm

/-- Strict original sampling convention. The masses can have any positive
finite prefix and every sample space universe is allowed. -/
theorem original_ancestors_on_sequences {α γ H C₀ B : ℝ} (A : RootAux.Admissible α γ)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    ∃ C L C₃ c : ℝ, 1 ≤ C ∧ 1 < L ∧ 1 ≤ C₃ ∧ 0 < c ∧
    (∀ (N : ℕ) (I : Finset ℕ) (e : ℝ), 0 < e →
      ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧ ∀ b : Fixed α,
        b.ξ ≤ ξ → Icc (-R) R ⊆ b.A → PhysicalGridBound α γ C b N I e) ∧
    ∀ (b : ℕ → Fixed α) (m : ℕ → ℝ), (∀ n, 0 < m n) → Tendsto m atTop (𝓝 0) →
      Tendsto (fun n => (b n).ξ) atTop (𝓝 0) →
      (∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, Icc (-R) R ⊆ (b n).A) →
      (∀ N : ℕ, ∃ e : ℕ → ℝ, Tendsto (fun n => e n / m n) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, PhysicalGridBound α γ C (b n) N (Finset.Icc 3 N) (e n)) →
      ∀ᶠ N : ℕ in atTop,
      ∃ E : ℕ → ℝ, (∀ n, 0 ≤ E n) ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ {Ω : Type w} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
          {d : ClockRoot.Driver P F α} (lo π₀ : FM),
        (∫ x, heatKernel H x ∂lo.toMeasure) ≤ C₀ →
        IsProbabilityMeasure π₀.toMeasure →
        Integrable (fun x : ℝ => x^2) π₀.toMeasure →
        (∫ x, x^2 ∂π₀.toMeasure) ≤ B →
        ∀ {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
        SchemePath d (b n).scheme γ (lo + (m n).toNNReal • π₀) X u →
        SchemePath d (b n).scheme γ lo Y v →
        ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, |y|≤1 →
        c*(N:ℝ)-E n ≤
          ∑ i ∈ (Finset.range (N+1)).filter (fun i : ℕ => (N:ℝ)/2 ≤ (i:ℝ)), (h i)^(-(powerIndex α γ+1/2)) *
            (let s := t-(h i).toNNReal
             ∫ w in {w | (∫ z, heatKernel (h i) (y-z) ∂(Y s w).toMeasure) ≤ C₃*(h i)^(powerIndex α γ)},
               (((gapState X Y s w : Measure ℝ) (Metric.ball y (L*r i))) /
                ((gapState X Y s w : Measure ℝ) univ)).toReal ∂Bias.law P (ratio X Y (m n)) 2) := by
  classical
  obtain ⟨C,L,C₃,c,hC,hL,hC₃,hc,thresh,all⟩ := ancestors_proof A hH hC₀ hB
  refine ⟨C,L,C₃,c,hC,hL,hC₃,hc,thresh,?_⟩
  intro b m hm hmzero hξ hA hrate
  let M := fun n => min (m n) 1
  have hp : ∀ n, 0 < M n := fun n => lt_min (hm n) zero_lt_one
  have heq : ∀ᶠ n in atTop, M n = m n := by
    filter_upwards [hmzero.eventually (gt_mem_nhds zero_lt_one)] with n hn
    exact min_eq_left hn.le
  have hrate' : ∀ N : ℕ, ∃ e : ℕ → ℝ, Tendsto (fun n => e n / M n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, PhysicalGridBound α γ C (b n) N (Finset.Icc 3 N) (e n) := by
    intro N
    obtain ⟨e,lim,hb⟩ := hrate N
    refine ⟨e,lim.congr' ?_,hb⟩
    filter_upwards [heq] with n hn
    exact congrArg ((e n) / ·) hn.symm
  filter_upwards [all b M hp (fun _ => min_le_right _ _) hξ hA hrate'] with N hN
  obtain ⟨E,hE,lim,ev⟩ := hN
  refine ⟨E,hE,lim,?_⟩
  filter_upwards [ev,heq] with n h hn
  rw [hn] at h
  intro Ω ms P ip F cp rc d lo π₀ hlo hπ hi hB' X Y u v hX hY t ht ht' y hy
  rw [sample_indices]
  have hh : c * (N : ℝ) - E n ≤
      reviewedSum P X Y N t (m n) y L (powerIndex α γ) C₃ := by
    refine all_spaces A (b:=b n) (lo:=lo) (hi:=lo + (m n).toNNReal • π₀)
      (Measure.le_add_right le_rfl) ht' (hm n) ?_ (d:=d) hX hY
    intro Ω' ms' P' ip' F' cp' rc' d' X' Y' u' v' hx' hy'
    unfold reviewedSum
    simp_rw [physicalAncestorObs_original]
    exact h (d:=d') lo π₀ hlo hπ hi hB' hx' hy' t ht ht' y hy
  unfold reviewedSum at hh
  simp_rw [physicalAncestorObs_original] at hh
  exact hh

end Unified.Local16.Ancestor14
end
