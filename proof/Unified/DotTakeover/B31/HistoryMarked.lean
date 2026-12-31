import Unified.DotTakeover.B31.HistoryLift
import Actual.StripMarks
import Actual.AttachLimit
import Unified.CoupleJump
import Unified.CoupleJumpCode

/-! Read both the compensated observations and a complete mark code from
the positive-time counts. Pulling back the compensated grid uses
uniqueness of the stochastic integral, not equality of marginal laws. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight MeasurableSpace Unified.Stable
namespace Mark


variable {Ω B : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α : Index} (D : MarkedPRM α P F)

theorem code_counts : Measurable[counts D] (Couple.jumpCode D) := by
  apply (@measurable_pi_iff Ω Couple.JumpIndex (fun _ => ℝ) (counts D) _ (Couple.jumpCode D)).mpr
  rintro ⟨n,t,x,z⟩
  have hp : ∀ p ∈ (Couple.jumpCell α (n,t,x,z)).carrier, 0 < p.1 := by
    rw [Couple.jumpCell_carrier]
    intro p h
    exact h.1.1
  exact (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
    ((count_known D _ hp).mono (le_aug P _) le_rfl)

theorem raw_counts {k : ℕ} (L : Layer α k) : Measurable[counts D] (Limit.raw D L) := by
  unfold Limit.raw
  apply @coordinates_meas Ω (counts D)
  intro i c hc
  have h := future_cell D L i hc (show (0:ℝ≥0) ≤ start i c from bot_le)
  simp only [Limit.raw,coordinate_at _ _ hc] at h
  exact h

variable [F.IsComplete P] [F.IsRightContinuous]

theorem stable_counts : Measurable[counts D] (Limit.stable D) := by
  apply @Measurable.of_eval Ω ℕ (fun _ => ℝ) (counts D)
  intro q
  let j := fun n : ℕ => n+1
  have hp : ∀ n, 0 < j n := fun n => Nat.succ_pos _
  have hj : Tendsto j atTop atTop := tendsto_add_atTop_nat 1
  obtain ⟨u,_,hu⟩ := (stable_coordinate hp hj D q).exists_seq_tendsto_ae
  let g := fun n ω => Limit.raw D (truncated α (hp (u n))) ω q
  have hg (n) : Measurable[counts D] (g n) :=
    (measurable_pi_apply q).comp (raw_counts D _)
  have he : (fun ω => Limit.stable D ω q) =ᵐ[P] (fun ω => limsup (fun n => g n ω) atTop) :=
    hu.mono fun ω hw => hw.limsup_eq.symm
  have hm : Measurable[counts D] (fun ω => limsup (fun n => g n ω) atTop) := by
    let : MeasurableSpace Ω := counts D
    exact Measurable.limsup hg
  exact (aug_meas hm he).mono aug_twice le_rfl

theorem stable_past {v : Paths.Field Ω}
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v) :
    ∀ t, now (jumpPair D v) t ≤ F t := by
  refine past (Z:=jumpPair D v) hv (limit_rep hv hl) ?_
  intro i c hc
  change Measurable[F (stop i c)] (fun ω => Limit.stable D ω (address i c))
  simp only [Limit.stable,coordinate_at _ _ hc,dite_eq_left hc]
  have hi := (stable_rect D i c hc).choose_spec
  obtain ⟨I,hI,ha,_⟩ := (D.exists_compensated_iff hi.predictable).mpr hi.localCost
  exact (aug_meas (ha (stop i c)) ((hi.unique hI).mono fun _ h => h (stop i c))).mono
    (aug_filter F _) le_rfl

variable {κ : Kernel Ω State} [IsMarkovKernel κ]

theorem stable_driver (hk : Causal F κ) :
    Limit.stable (driver D hk) =ᵐ[extended (P.compProd κ)]
      Limit.stable D ∘ outcome (P.compProd κ) := by
  let E := driver D hk
  let f := outcome (P.compProd κ)
  have hf := preserves (first_law P κ)
  have ha (t) : @Measurable (Extension (P.compProd κ)) Ω
      (joined (P.compProd κ) F t) (F t) f :=
    Measurable.of_comap_le (embed_past _ F t)
  have he (A) : (fun z => D.count A (f z)) =ᵐ[extended (P.compProd κ)] E.count A :=
    EventuallyEq.rfl
  have h (q : ℕ) : ∀ᵐ z ∂extended (P.compProd κ), Limit.stable E z q = Limit.stable D (f z) q := by
    cases hq : Encodable.decode (α:=ℕ × Node) q with
    | none => exact ae_of_all _ (fun z => by simp only [Limit.stable,coordinates,hq])
    | some p =>
      obtain ⟨i,c⟩ := p
      by_cases hc : 2 ≤ c.1
      · have hi := (stable_rect D i c hc).choose_spec
        have hj := (stable_rect E i c hc).choose_spec
        have hp := Couple.compensated_lift hf ha he hi
        filter_upwards [hj.unique hp] with z hz
        simp only [Limit.stable,coordinates,hq,ite_eq_left hc,dite_eq_left hc]
        exact hz (stop i c)
      exact ae_of_all _ (fun z => by simp only [Limit.stable,coordinates,hq,if_neg hc,dif_neg hc])
  exact (ae_all_iff.mpr h).mono fun _ hz => funext hz

instance space_nonempty : Nonempty Space := ⟨encode 0⟩

theorem mix_driver {L : Ω → B} {Z : Ω → State} (hL : Measurable[F 0] L)
    (hz : Measurable Z) {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {g : Ω → E} (hg : Measurable[counts D] g) :
    ∀ᵐ b ∂P.map L, let Q := P.compProd (draw D L Z b);
      (extended Q).map (fun z => ((added Q z).1,g (outcome Q z))) =
        condDistrib (fun ω => ((Z ω).1,g ω)) L P b := by
  let read : View (counts D) → E := fun ω => g ω
  have hread : Measurable read := fun _ hs => hg hs
  let f : View (counts D) × State → Space × E := fun p => (p.2.1,read p.1)
  have hm : Measurable f :=
    (measurable_fst.comp measurable_snd).prodMk (hread.comp measurable_fst)
  have h := mix (hL.mono (F.le _) le_rfl) (observe_counts D) (counts_indep D hL) hz hm
  filter_upwards [h] with b hb
  let Q := P.compProd (draw D L Z b)
  have hg' := hg.mono (counts_le D) le_rfl
  have h₁ : Measurable (fun z => ((added Q z).1,g (outcome Q z))) :=
    (meas_added Q).fst.prodMk (hg'.comp (meas_outcome Q))
  have h₂ : Measurable (fun p : Ω × State => (p.2.1,g p.1)) :=
    (measurable_fst.comp measurable_snd).prodMk (hg'.comp measurable_fst)
  refine Eq.trans (b:=Q.map (fun p => (p.2.1,g p.1))) ?_ hb
  ext s hs
  rw [Measure.map_apply h₁ hs,Measure.map_apply h₂ hs]
  rfl

end Mark
end SHEUnified.Group11.Fibre
