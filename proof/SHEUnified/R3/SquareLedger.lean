import SHEUnified.R3.SquareAtoms
import SHEUnified.R3.SquareReward
import SHEUnified.R3.SiteMean

open MeasureTheory Set Unified.Theory14 Unified.Theory14.Dual
open Unified.Theory14.Candidates
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} {L : Model D} {T : ℝ≥0}
    {N : ℤ → Ω → Measure Raw} {τ : Ω → WithTop ℝ≥0} {U X : ℝ≥0 × Ω → Profile}
    {ω : Ω} {R : ℝ} {f : Profile}

def preMass (L : Model D) (τ : Ω → WithTop ℝ≥0) (U : ℝ≥0 × Ω → Profile)
    (p : ℝ≥0 × Ω) : ℝ := mass L (Unified.Theory13.live τ U p)

def layerReward (L : Model D) (N : ℤ → Ω → Measure Raw) (τ : Ω → WithTop ℝ≥0)
    (U : ℝ≥0 × Ω → Profile) (ω : Ω) :=
  ∑ i ∈ D, squarePaid L (N i) (preMass L τ U) (Events.threshold L τ U i) ω

theorem stopped_records (h : Good L T (positive N) ω)
    {i : ℤ} (hi : i ∈ D) {q : ℝ≥0 × Ω → ℝ} {b : ℝ} (hb : ∀ p, q p ≤ b) :
    Events.Records (N i ω) (Events.accept q ω) (Events.read (N i ω) (Events.accept q ω)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt b
  have hv : Events.Records (positive N i ω) (Events.box n)
      (Events.read (positive N i ω) (Events.box n)) := h.2.2 ⟨i,hi⟩ n
  have hr := records_intersection (μ := N i ω) axis_meas hv
  have ha : Events.accept q ω ⊆ Events.box n ∩ positiveAxis :=
    fun p hp => ⟨⟨hp.1,hp.2.trans ((hb _).trans hn.le)⟩,mem_univ _,mem_univ _,hp.1⟩
  have hc := hr.select (Events.accept q ω)
  rw [inter_eq_self_of_subset_right ha] at hc
  rwa [hc.read_eq]

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}

theorem square_pre_mass (C : StoppedChain L T P F N f R τ X U) :
    Measurable[F.predictable] (preMass L τ U) ∧
    ∀ p, 0 ≤ preMass L τ U p ∧ preMass L τ U p ≤ R := by
  have hr : 0 ≤ R := (mul_nonneg L.hl.le (Finset.sum_nonneg C.initial)).trans C.above.le
  constructor
  · have hw (i : ℤ) (hi : i ∈ D) :
        Measurable[F.predictable] (fun p => Unified.Theory13.live τ U p i) := by
      simp only [Unified.Theory13.live,ite_apply,Pi.zero_apply]
      exact Unified.Theory13.stopped_left (x := fun p => X p i) (u := fun p => U p i) C.stop
        (fun s => C.adapted s i hi) (fun ω s ht hs => C.left ω s ht hs i hi)
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurable_const.mul (Finset.measurable_fun_sum D hw)
  · intro p
    obtain ⟨hp,hm⟩ := Unified.Theory13.before_bound hr C.before C.left p
    exact ⟨mul_nonneg L.hl.le (Finset.sum_nonneg hp),hm⟩

/-- On each good record the raw Poisson integrals coincide with the finite
sums over precisely the atoms that were accepted by the stopped chain. -/
theorem square_rewards_on_record (C : StoppedChain L T P F N f R τ X U)
    (h : Good L T (positive N) ω) :
    ∃ A : ℤ → Finset Raw, MassAtoms L N τ U ω A ∧
      layerReward L N τ U ω = ∑ i ∈ D, ∑ p ∈ A i, atomSquare L (Unified.Theory13.live τ U) ω p := by
  classical
  let q := Events.threshold L τ U
  let v (i : ℤ) := Events.read (N i ω) (Events.accept (q i) ω)
  let A (i : ℤ) := (v i).toFinset
  let g := atomSquare L (Unified.Theory13.live τ U) ω
  have hr : 0 ≤ R := (mul_nonneg L.hl.le (Finset.sum_nonneg C.initial)).trans C.above.le
  have hq (i) (hi : i ∈ D) := stopped_threshold L C.stop C.adapted hr C.before C.left ⟨i,hi⟩
  have hv (i) (hi : i ∈ D) : Events.Records (N i ω) (Events.accept (q i) ω) (v i) :=
    stopped_records h hi (fun p => ((hq i hi).2 p).2)
  refine ⟨A,?_,?_⟩
  · intro i hi p
    rw [show A i = (v i).toFinset from rfl,List.mem_toFinset,(hv i hi).mem]
    exact ⟨fun h => ⟨hi,h.2,h.1⟩,fun h => ⟨h.2.2,h.2.1⟩⟩
  · apply Finset.sum_congr rfl
    intro i hi
    let V (p : Raw) := ENNReal.ofReal (g p)
    have he : Unified.Theory13.raw (N i)
        (thinTest (q i) (squareReward L (preMass L τ U))) ω =
        ∫⁻ p in Events.accept (q i) ω, V p ∂N i ω := by
      have hm : Measurable[F.predictable] (q i) := (hq i hi).1
      rw [Unified.Theory13.raw,← lintegral_indicator (Events.accept_section hm ω)]
      apply lintegral_congr
      intro p
      change (if 0 < p.2.2 ∧ p.2.2 ≤ q i (p.1,ω) then V p else 0) = _
      by_cases hp : 0 < p.2.2 ∧ p.2.2 ≤ q i (p.1,ω)
      · rw [if_pos hp]
        exact (indicator_of_mem (show p ∈ Events.accept (q i) ω from hp) V).symm
      · rw [if_neg hp]
        exact (indicator_of_notMem (show p ∉ Events.accept (q i) ω from hp) V).symm
    change (Unified.Theory13.raw (N i) (thinTest (q i)
      (squareReward L (preMass L τ U))) ω).toReal = ∑ p ∈ (v i).toFinset, g p
    rw [he,(hv i hi).lintegral,← List.sum_toFinset V (hv i hi).ordered.nodup,
      ENNReal.toReal_sum (fun p _ => ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun p hp => ENNReal.toReal_ofReal ?_
    have hm := ((hv i hi).mem p).mp (List.mem_toFinset.mp hp)
    have ha : (⟨i,hi⟩,p) ∈ points D (positive N) ω := by
      change 1 ≤ positive N i ω {p}
      rw [positive_atom _ _ _ hm.1.1]
      exact hm.2
    exact reward_nonnegative L ((square_pre_mass C).2 (p.1,ω)).1
      (L.hε.le.trans (h.1 _ ha).2) p.1

end SHEUnified.R3
