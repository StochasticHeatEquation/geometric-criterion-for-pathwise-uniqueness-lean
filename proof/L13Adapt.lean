import L13Source

/- One Euler error step transports left-endpoint measurability and square
   integrability. Only the defect of the target is required at the right
   endpoint. No adaptedness or moment hypothesis on an Euler trial. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology OrderChain.Stability
namespace OrderChain.Propagation
open OrderChain.Rank (H act)
open OrderChain.Stability (coef)
open OrderChain.Coordinate (inc)
open OrderChain.Smooth (Frame)
set_option maxHeartbeats 700000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Frame} {s t : ℝ≥0} {L : ℝ} {S : H →L[ℝ] H} {G : Ω → Fin R.width → ℝ → ℝ}
   {x v : Ω → H}

structure Bounds (F : Filtration ℝ≥0 m) (R : Frame) (s : ℝ≥0) (L : ℝ)
    (G : Ω → Fin R.width → ℝ → ℝ) : Prop where
  nonneg : 0 ≤ L
  joint : ∀ i, Measurable[(F s).prod (borel ℝ)] (fun p : Ω × ℝ => G p.1 i p.2)
  bound : ∀ ω i y, |G ω i y| ≤ L

lemma Bounds.spatial (h : Bounds F R s L G) (ω : Ω) (i : Fin R.width) :
    Measurable (G ω i) := by
  have hm := h.joint i
  let : MeasurableSpace Ω := F s
  exact hm.comp (measurable_const.prodMk measurable_id)

lemma Bounds.adapt (h : Bounds F R s L G) (S : H →L[ℝ] H) (hd : Measurable[F s] (x-v))
    (i : Fin R.width) : Measurable[F s] (coef R S G x v i) := by
  have hm := h.joint i
  have hn := h.nonneg
  have hb := h.bound
  let : MeasurableSpace Ω := F s
  exact S.continuous.measurable.comp (Spatial.measurable_act (G:=fun ω => G ω i)
    hm hn (fun ω => hb ω i) hd)

lemma right (W : SheTheorem.WhiteNoise P F) (hst : s ≤ t) (i : Fin R.width) :
    Measurable[F t] (inc R W i s t) := by
  have ht := (Coordinate.adapted R W i t).measurable
  have hs := (Coordinate.adapted R W i s).measurable.mono (F.mono hst) le_rfl
  let : MeasurableSpace Ω := F t
  exact ht.sub hs

theorem transport (W : SheTheorem.WhiteNoise P F) (hst : s ≤ t)
    (h : Bounds F R s L G) (hs : ∀ z, ‖S z‖ ≤ ‖z‖) {r z : Ω → H}
    (hd : Measurable[F s] (x-v)) (hm : MemLp (x-v) 2 P)
    (hr : Measurable[F t] r) (hn : MemLp r 2 P)
    (hz : ∀ ω, z ω = S (x ω - v ω) +
      (∑ i, inc R W i s t ω • coef R S G x v i ω) + r ω) :
    Measurable[F t] z ∧ MemLp z 2 P := by
  let u := fun i ω => inc R W i s t ω • coef R S G x v i ω
  have hu (i) : Measurable[F t] (u i) := by
    have hi := right W hst i
    have ha := (h.adapt S hd i).mono (F.mono hst) le_rfl
    let : MeasurableSpace Ω := F t
    exact hi.smul ha
  have hp (i) : MemLp (u i) 2 P := by
    apply Coordinate.adapted_mem R W i hst (h.adapt S hd i)
    apply hm.of_le_mul (c:=L) (((h.adapt S hd i).mono (F.le _) le_rfl).aestronglyMeasurable)
    exact ae_of_all _ fun ω => (hs _).trans
      (Stability.act_norm (h.spatial ω i) h.nonneg (h.bound ω i) _)
  have hd' : Measurable[F t] (fun ω => S (x ω - v ω)) :=
    S.continuous.measurable.comp (hd.mono (F.mono hst) le_rfl)
  have hm' : MemLp (fun ω => S (x ω - v ω)) 2 P :=
    hm.of_le_mul (c:=1) ((hd'.mono (F.le _) le_rfl).aestronglyMeasurable)
      (ae_of_all _ fun ω => by rw [one_mul]; exact hs _)
  rw [show z = (fun ω => S (x ω - v ω)) + (fun ω => ∑ i, u i ω) + r from funext hz]
  constructor
  · let : MeasurableSpace Ω := F t
    exact (hd'.add (Finset.measurable_fun_sum Finset.univ (f:=u) fun i _ => hu i)).add hr
  exact (hm'.add (memLp_finsetSum Finset.univ (f:=u) fun i _ => hp i)).add hn

end OrderChain.Propagation
#check OrderChain.Propagation.transport
#print axioms OrderChain.Propagation.transport
