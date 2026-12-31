import DS5GateS25Stats09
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
open Unified.Local17.Zoom (changed)
open SHEClosed.Actual.Tight.Series (MarkedPath)
open DS5.Box DS5.Moments DS5.Results DS5.Accepted DS5.Freeze DS5.Gauss
open scoped NNReal ENNReal ProbabilityTheory Unified.Conv BoundedContinuousFunction Classical
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 340000
universe u
variable {L γ q b C : ℝ}


theorem marked_trials (i : Stable.Index) (hL : 0 < L)
    (hγ : 1/(i.val:ℝ) ≤ γ) (hγ' : γ < 1) (hj : i.val*γ < q) (hq : q < i.val)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 < C) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
    ∃ d A₀ K₀ p₀ : ℝ, 0 < d ∧ 0 < A₀ ∧ 0 < K₀ ∧ 0 < p₀ ∧
    ∀ N : ℕ, 1 ≤ N → ∀ {h : ℝ}, h = b^N →
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {Q H K A : ℝ} (p : Trial P F Q H (powerIndex i.val γ + 1/2) K A h)
      {μ : State} {X : Paths.Process Ω} {x : Paths.Field Ω}
      (D₀ : MarkedPRM i P F) (reg : Fixed i.val),

      A₀ ≤ A → MarkedPath D₀ reg.scheme γ μ X x →
      Screen p X (powerIndex i.val γ) L b C N →
      Room reg (ξ₀ * h^(powerIndex i.val γ)) 1 →
      ∀ (hh : 0 < h) (θ : Ω → Ω),
      Raise (normalizedMarks D₀ (p.t-h.toNNReal) (Real.toNNReal_pos.mpr hh) p.x) ε θ →
      ∃ Δ : Ω → State, Measurable[F p.t] Δ ∧
        (∀ᵐ z ∂P, 0 < p.w z → X p.t (θ z) = X p.t z + Δ z) ∧
        Ticket p X θ Δ (.marked D₀) (powerIndex i.val γ) d K₀ p₀ := by
  have ad : RootAux.Admissible i.val γ := ⟨i.property.1,i.property.2.le,hγ,hγ'⟩
  obtain ⟨ξ₀,hξ,small⟩ := DS5.Final.stable_moments.{u} i hL hγ hγ' hj hq
  refine ⟨ξ₀,hξ,?_⟩
  filter_upwards [small] with ε hε
  obtain ⟨he,c,U,hc₀,_,source⟩ := hε
  let cost := outputBound (Pair.price 1 i.val γ q (Pair.jumpK i q)) (ENNReal.ofReal U)
  have hn : 0 ≤ cost := by
    unfold cost outputBound
    exact le_trans ENNReal.toReal_nonneg (le_max_left _ _)
  obtain ⟨d,A₀,K₀,p₀,hd,hA,hK,ht,gate⟩ := uniform.{u} ad hj hq hb hb' hc hc₀ hn
  refine ⟨he,d,A₀,K₀,p₀,hd,hA,hK,ht,?_⟩

  intro N hN h hpow Ω m P pr F rc fc Q H K A p μ X x D₀ reg cap sol screen room hh θ sh
  have orig : SchemePath (.marked D₀) reg.scheme γ μ X x := by simpa only [SchemePath] using sol
  rcases fill_start orig screen with null|⟨g,mg,gbox,agree⟩
  · exact ⟨fun _ => 0,measurable_const,null.mono fun _ h hw => False.elim (h hw),
      ∅,@MeasurableSet.empty Ω (F p.t),ae_of_all _ fun _ h => False.elim h,
      null.mono fun _ h hw => False.elim (h hw)⟩
  let r := h.toNNReal
  let hr : 0 < r := Real.toNNReal_pos.mpr hh
  have hr' : (r:ℝ) = h := Real.coe_toNNReal _ hh.le
  have hu : h ≤ 1 := hpow.trans_le (pow_le_one₀ hb.le hb'.le)
  have htime : r ≤ p.t := Real.toNNReal_le_iff_le_coe.mpr (by linarith [p.tx.1])
  let s := p.t-r
  let k := powerIndex i.val γ
  let a := normalizedFixed (i:=i) reg hr k p.x
  let G := Shift.filtration (τ:=fun _ => s/r) (at_stop (Local17.Zoom.changed F hr) (s/r))
  let D := normalizedMarks D₀ s hr p.x
  have hg : G 0 = F (p.t-r) := by
    rw [show G 0 = F (s+r*0) from normalized_clock F s hr 0,mul_zero,add_zero]
  have et : s+r*1 = p.t := by rw [mul_one]; exact tsub_add_cancel_of_le htime
  have hg' : G 1 = F p.t := by rw [show G 1 = F (s+r*1) from normalized_clock F s hr 1,et]
  have m₀ : Measurable[G 0] g := hg.symm ▸ mg
  have bounds := room_at_scale p hh hu room
  have ha : spaceBox ⊆ a.A := by
    change spaceBox ⊆ (fun y => p.x+Real.sqrt r*y) ⁻¹' reg.A
    rw [hr']
    exact bounds.2 i.property.2
  have sm : a.ξ ≤ ξ₀ := by
    change reg.ξ / (r:ℝ)^k ≤ ξ₀
    rw [hr']
    exact bounds.1
  obtain ⟨⟨ρ,ip,K',mk,f,rep,restart⟩,src⟩ :=
    source a.ξ a.pos a.A a.interval (a.bounded i.property.2) ha sm
  obtain ⟨_,ms,_,hs,_⟩ := src ρ K' f rep D g m₀ gbox
  have hfit : ∀ᵐ z ∂P, z ∈ active p → ∀ t, scaledX s r k p.x X t z =
      (f (g z,fullArray D .all z)).val t := by
    filter_upwards [marked_zoom_restart D₀ s hr p.x reg sol rep] with z hz hpos t
    rw [agree z hpos]
    simpa only [scaledX,k,hr',s,r,Real.coe_toNNReal _ hh.le] using hz t
  have last : ∀ z, scaledX s r k p.x X 1 z = focus h k p.x (X p.t z) := by
    intro z
    rw [scaledX,et,hr']
  obtain ⟨δ,md,ord,snap,stat⟩ := real_statistics p hh hg hg' hγ hγ' hj hq a
    (original_scaled D₀ s hr p.x reg sol) (original_readable D₀ s hr p.x reg sol) he ha sh last hfit ms hs
  have res := gate N hN hpow p (D:=(.marked D₀)) (reg:=reg) (θ:=θ) cap orig screen stat ord
  exact ⟨δ,md,ord,res.1 snap⟩

#print axioms marked_trials
end DS5.Gate09
