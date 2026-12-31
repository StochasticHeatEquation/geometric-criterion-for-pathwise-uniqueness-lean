import DS5GateRaw09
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
set_option maxHeartbeats 4700000
universe u
variable {L γ q b C : ℝ}


theorem actual_white (hL : 0 < L)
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
      ((∀ᵐ z ∂P, ¬ 0 < p.w z) ∧
        (∀ᵐ w ∂P, 0 < p.w w → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] w)) ∨
      ∃ hh : 0 < h,
      let s := p.t-h.toNNReal
      let G := clock F s (Real.toNNReal_pos.mpr hh)
      let W := whiteAfter W₀ s (Real.toNNReal_pos.mpr hh) p.x
      let ξ := reg.ξ / h^(powerIndex 2 γ)
      ∃ (hp : 0 < ξ) (ρ : Measure G23.JointLaw.WhiteData) (_ : IsProbabilityMeasure ρ)
        (K' : Laws G23.JointLaw.WhiteData) (_ : IsMarkovKernel K')
        (f : Reader G23.JointLaw.WhiteData) (g : Ω → State),
      RepresentsFamily (WhiteLaw.{0} (white_reg ξ hp) γ) ρ K' f ∧
      WhiteRestart.{u} ρ f ∧ Measurable[G 0] g ∧ (∀ᵐ z ∂P, g z ∈ Local18.box L) ∧
      (∀ z, 0 < p.w z → g z = focus h (powerIndex 2 γ) p.x (X s z)) ∧
      let bottom := rule (read f) g (whiteRecord W)
      let top := rule (read f) g (encode ∘ DS5.Mass.shiftedCode W)
      let edit := DS5.Mass.white ξ γ top
      Paths.PredictableField G.predictable bottom ∧ Paths.PredictableField G.predictable top ∧
      (∀ᵐ z ∂P, (OrderChain.StabilityB.Bridge.asSource 1
        (forcing ξ γ top) (zeroAtoms G) z).toMeasure = edit z) ∧
      (RawWhite W (DotCM.Mix.whole hp) γ bottom top →
        (∀ᵐ z ∂P, ∀ᵐ r ∂area, fld bottom (z,r) ≤ fld top (z,r)) ∧
        ∃ (ms : Measurable edit),
        let S := boxed edit ms
        supportedBox P S ∧
        ∃ (hf : ∀ᵐ z ∂P, IsFiniteMeasure (S z)) (hm : (∫⁻ z, S z univ ^ q ∂P) < ∞),
        ∀ (θ : Ω → Ω) (Δ : Ω → State)
          {Y : Paths.Process Ω} {v : Paths.Field Ω} {b₀ : ℝ≥0 → Ω → ℝ → ℝ}
          {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}
          {ι : Type} [Countable ι] {basis₁ : HilbertBasis ι ℝ ℝ}
          (e : Response P G 2 γ S Y v b₀ J M),
        let data := e.data hf hm
        Tail.Walsh W basis₁ data.coeff data.clock J →
        Tail.Walsh W Conv.basis (Pair.heat_pred data.coeff 1)
          (Pair.heat_fin (by norm_num : (0:ℝ)<2) data.clock) M →
        Prefix S P Y 1 ((SHEUnified.Group11.Source.WhiteData.through W data.coeff data.energy).noise 1) →
        (∀ᵐ z ∂P, (Δ z).toMeasure =
          restore h (powerIndex 2 γ + 1/2) p.x (Y 1 z).toMeasure) →
        (∀ᵐ z ∂P, 0 < p.w z → X p.t (θ z) = X p.t z + Δ z) →
        Ticket p X θ Δ (.white W₀) (powerIndex 2 γ) d K₀ p₀ ∧
        ((∀ᵐ z ∂P, z ∈ selected p X θ Δ (.white W₀) (powerIndex 2 γ) d K₀ → θ z ≠ z → z ∈ p.cut) →
          ∀ᵐ w ∂P, 0 < p.w w → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] w)) := by
  have ad : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hγ,hγ'⟩
  obtain ⟨ξ₀,c,U,hξ,hc₀,_,source⟩ := DS5.Final.gaussian_moments.{u} hL hγ hγ' hj hq
  let cost := outputBound (Pair.price 1 2 γ q (Pair.whiteK q)) (ENNReal.ofReal U)
  have hn : 0 ≤ cost := by
    unfold cost outputBound
    exact le_trans ENNReal.toReal_nonneg (le_max_left _ _)
  obtain ⟨d,A₀,K₀,p₀,hd,hA,hK,ht,gate⟩ := uniform.{u} ad hj hq hb hb' hc hc₀ hn
  refine ⟨ξ₀,d,A₀,K₀,p₀,hξ,hd,hA,hK,ht,?_⟩
  intro N hN h he Ω m P pr F rc fc Q H K A p μ X x W₀ reg cap sol screen room
  rcases fill_start sol screen with null|⟨g,mg,gbox,agree⟩
  · exact Or.inl ⟨null,null.mono fun _ h hw => False.elim (h hw)⟩
  have hh : 0 < h := he.symm ▸ pow_pos hb N
  have hu : h ≤ 1 := he.trans_le (pow_le_one₀ hb.le hb'.le)
  let s := p.t-h.toNNReal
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
  refine Or.inr ⟨hh,hp,ρ,ip,K',mk,f,g,rep,restart,m₀,gbox,agree,lowerPred,upperPred,
    actual_source scalar,?_⟩
  intro raw
  have lin := raw_mild W (DotCM.Mix.whole hp) ad.pos.le hγ'.le lowerPred upperPred scalar raw
  have cmp := compare_area W (DotCM.Mix.whole hp) ad.pos.le hγ'.le lowerPred upperPred ⟨scalar,lin⟩
  obtain ⟨ms,hf,hs⟩ := bound cmp
  obtain ⟨supp,eq,mom⟩ := boxed_source ms (ae_of_all _ (white_carrier _ _ _)) hf
    (by linarith : 1 < q) hs
  refine ⟨cmp,ms,supp,hf,mom,?_⟩
  intro θ Δ Y v b₀ J M ι ct basis₁ e data j k weak scale ord
  have stat := white_statistics (p:=p) (W:=W) (basis₁:=basis₁) hg hh hγ hγ' hj hq
    data j k weak supp hs (eq.mono fun _ h _ => h) scale
  have res := gate N hN he p (D:=(.white W₀)) (reg:=reg) (θ:=θ) cap sol screen stat ord
  exact ⟨res.1 (snapshot_of_restore (G:=G) (Y:=Y) (p:=p) hh (at_one p hh hu).le
    (e.adapted 1) scale),res.2⟩

#check @actual_white
#print axioms actual_white
end DS5.Gate09
