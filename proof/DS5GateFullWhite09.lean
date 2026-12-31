import DS5GateAtScale09
import DS5GateLanding09
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex focus)
open Unified.Mild Unified.Gaussian Unified.Conv Unified.Stable
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group11 SHEUnified.Group11.Source
open G23.JointLaw (WhiteLaw MarkedLaw whiteRecord MarkedData)
open Group17.StableArray (fullArray)
open DotCM.Mix (restore supportedBox outputBound)
open DS5.Box DS5.Moments DS5.Results DS5.Accepted DS5.Freeze DS5.Gauss
open scoped NNReal ENNReal ProbabilityTheory Unified.Conv BoundedContinuousFunction Classical
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 6400000
universe u
variable {L γ q b C : ℝ}


theorem physical_white (hL : 0 < L)
    (hγ : 1/(2:ℝ) ≤ γ) (hγ' : γ < 1) (hj : 2*γ < q) (hq : q < 2)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 < C) :
    ∃ ξ₀ d A₀ K₀ p₀ : ℝ, 0 < ξ₀ ∧ 0 < d ∧ 0 < A₀ ∧ 0 < K₀ ∧ 0 < p₀ ∧
    ∀ N : ℕ, 1 ≤ N → ∀ {h : ℝ}, h = b^N →
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {Q H K A : ℝ} (p : Trial P F Q H (powerIndex 2 γ + 1/2) K A h)
      {μ : State} {X : Paths.Process Ω} {x : Paths.Field Ω}
      (W₀ : WhiteNoise P F) (reg : Fixed 2),
      A₀ ≤ A → SchemePath (.white W₀) reg.scheme γ μ X x →
      Screen p X (powerIndex 2 γ) L b C N →
      Room reg (ξ₀ * h^(powerIndex 2 γ)) 1 →
      let s := p.t-h.toNNReal
      ∃ Δ : Ω → State, Measurable[F p.t] Δ ∧
        Landing p X Δ (.white W₀) (powerIndex 2 γ) d K₀ p₀ ∧
        ∀ {ρ₀ : Measure G23.JointLaw.WhiteData} {K' : Laws G23.JointLaw.WhiteData}
          [IsMarkovKernel K'] {f₀ : Reader G23.JointLaw.WhiteData},
          RepresentsFamily (WhiteLaw.{0} reg.regular γ) ρ₀ K' f₀ →
            ∀ᵐ z ∂P, 0 < p.w z →
              edited W₀ s h.toNNReal p.x μ f₀ p.t z = X p.t z + Δ z := by
  have ad : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hγ,hγ'⟩
  obtain ⟨ξ₀,c,U,hξ,hc₀,_,source⟩ := DS5.Final.gaussian_moments.{u} hL hγ hγ' hj hq
  let cost := outputBound (Pair.price 1 2 γ q (Pair.whiteK q)) (ENNReal.ofReal U)
  have hn : 0 ≤ cost := by
    unfold cost outputBound
    exact le_trans ENNReal.toReal_nonneg (le_max_left _ _)
  obtain ⟨d,A₀,K₀,p₀,hd,hA,hK,ht,gate⟩ := uniform_landing.{u} ad hj hq hb hb' hc hc₀ hn
  refine ⟨ξ₀,d,A₀,K₀,p₀,hξ,hd,hA,hK,ht,?_⟩
  intro N hN h he Ω m P pr F rc fc Q H K A p μ X x W₀ reg cap sol screen room
  intro s
  rcases fill_start sol screen with null|⟨g,mg,gbox,agree⟩
  · refine ⟨fun _ => 0,measurable_const,⟨∅,(F p.t).measurableSet_empty,
      ae_of_all _ (fun _ h => False.elim h),null.mono fun _ h hw => False.elim (h hw)⟩,?_⟩
    intro ρ₀ K' mk f₀ rep₀
    exact null.mono fun _ h hw => False.elim (h hw)
  have hh : 0 < h := he.symm ▸ pow_pos hb N
  have hu : h ≤ 1 := he.trans_le (pow_le_one₀ hb.le hb'.le)
  let G := clock F s (Real.toNNReal_pos.mpr hh)
  let W := whiteAfter W₀ s (Real.toNNReal_pos.mpr hh) p.x
  let ξ := reg.ξ / h^(powerIndex 2 γ)
  have hg : G 0 = F (p.t-h.toNNReal) := at_zero F s _
  have m₀ : Measurable[G 0] g := hg.symm ▸ mg
  have hp : 0 < ξ := div_pos reg.pos (Real.rpow_pos_of_pos hh _)
  have sx : ξ ≤ ξ₀ := (room_at_scale p hh hu room).1
  obtain ⟨⟨ρ,ip,K',mk,f,rep,restart⟩,src⟩ := source ξ hp sx
  obtain ⟨lowerPred,bound⟩ := src ρ K' f rep W g m₀ gbox
  have upperPred := top_pred W hp hγ hγ' rep m₀
  have scalar := actual_scalar W hp hγ hγ' rep m₀
  have raw := actual_raw W hp ⟨hγ,hγ'⟩ rep m₀
  have lin := raw_mild W (DotCM.Mix.whole hp) ad.pos.le hγ'.le lowerPred upperPred scalar raw
  have cmp := compare_area W (DotCM.Mix.whole hp) ad.pos.le hγ'.le lowerPred upperPred ⟨scalar,lin⟩
  obtain ⟨ms,hf,hs⟩ := bound cmp
  obtain ⟨supp,eq,mom⟩ := boxed_source ms (ae_of_all _ (white_carrier _ _ _)) hf
    (by linarith : 1 < q) hs
  obtain ⟨_,J,M,e,j,k,pre,sp⟩ := actual_response W hp ⟨hγ,hγ'⟩ rep m₀
  let Y := inc (lowerPath W f g) (upperPath W f g)
  let Δ := fun z => lift h (powerIndex 2 γ) p.x (Y 1 z)
  have md : Measurable[F p.t] Δ := (lift_meas h _ _).comp
    ((e.adapted 1).mono (at_one p hh hu).le le_rfl)
  have scale : ∀ᵐ z ∂P, (Δ z).toMeasure =
      restore h (powerIndex 2 γ + 1/2) p.x (Y 1 z).toMeasure := ae_of_all _ fun _ => rfl
  let data := e.data (q:=q) hf mom
  have stat := white_statistics (p:=p) (W:=W) (basis₁:=oneBasis) hg hh hγ hγ' hj hq
    data j k (pre data.energy) supp hs (eq.mono fun _ h _ => h) scale
  have hit := gate N hN he p (D:=(.white W₀)) (reg:=reg) cap sol screen stat
    (snapshot_of_restore (G:=G) (Y:=Y) (p:=p) hh (at_one p hh hu).le (e.adapted 1) scale)
  refine ⟨Δ,md,hit,?_⟩
  intro ρ₀ K'' mk₀ f₀ rep₀
  have time : s + h.toNNReal * 1 = p.t := by
    rw [mul_one,tsub_add_cancel_of_le (show h.toNNReal ≤ p.t from
      Real.toNNReal_le_iff_le_coe.mpr (by linarith [p.tx.1]))]
  filter_upwards [gap_at_scale W₀ s (Real.toNNReal_pos.mpr hh) (Real.coe_toNNReal _ hh.le).symm p.x reg sol hp rep rep₀ m₀] with z hz hw
  have eq := hz (agree z hw) 1 le_rfl
  rw [time] at eq
  exact eq

#print axioms physical_white
end DS5.Gate09
