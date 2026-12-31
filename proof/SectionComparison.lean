import BoundaryRoute

/- Exploratory. The positive part is taken only after the signed identity
has been integrated against the space weight. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

noncomputable def scalarIncrement (G : ℝ → ℝ) (k : ℝ) (n : ℕ) (s : ℝ) :=
  max ((∫ r in Icc (0:ℝ) 1, G (s+scale n*r)-Real.exp (scale n*r/2)*G s) / scale n ^ k) 0

theorem scalarMeasurable {G : ℝ → ℝ} (loc : LocallyIntegrableOn G (Ioi 0))
    {a b : ℝ} (ha : 0 < a) (k : ℝ) (n : ℕ) :
    AEStronglyMeasurable (scalarIncrement G k n) (volume.restrict (Icc a b)) := by
  have m := (loc.integrableOn_compact_subset (t := Icc a (b+1))
    (fun _ ht => ha.trans_le ht.1) isCompact_Icc).aestronglyMeasurable
  let g := m.mk G
  have mg : Measurable g := m.stronglyMeasurable_mk.measurable
  have h : Measurable (fun p : ℝ × ℝ => g (p.1+scale n*p.2)-Real.exp (scale n*p.2/2)*g p.1) :=
    (mg.comp (by fun_prop)).sub ((by fun_prop : Measurable
      (fun p : ℝ × ℝ => Real.exp (scale n*p.2/2))).mul (mg.comp measurable_fst))
  have a0 : Measurable (scalarIncrement g k n) :=
    ((h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc 0 1))).measurable.div
      measurable_const).max measurable_const
  refine a0.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Icc le_rfl (le_add_of_nonneg_right zero_le_one)) m.ae_eq_mk] with s hs e
  have q : QuasiMeasurePreserving (fun r : ℝ => s+scale n*r) volume volume :=
    (measurePreserving_add_left volume s).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume (scalePos n).ne')
  have z : MapsTo (fun r : ℝ => s+scale n*r) (Icc 0 1) (Icc a (b+1)) := by
    intro r hr
    exact ⟨hs.1.trans (le_add_of_nonneg_right (mul_nonneg (scalePos n).le hr.1)),
      add_le_add hs.2 ((mul_le_of_le_one_right (scalePos n).le hr.2).trans
        (pow_le_one₀ (by norm_num) (by norm_num)))⟩
  unfold scalarIncrement
  congr 2
  apply integral_congr_ae
  filter_upwards [(q.restrict z).ae m.ae_eq_mk] with r he
  simp only [g,← he,← e]

theorem scalarUpper (G : ℝ → ℝ) (k : ℝ) (n : ℕ) (s : ℝ) :
    (∫ r in Icc (0:ℝ) 1, G (s+scale n*r)-Real.exp (scale n*r/2)*G s) ≤
      scale n ^ k * scalarIncrement G k n s := by
  rw [mul_comm]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (scalePos n) k)).mp (le_max_left _ _)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {Φ : FiniteMeasure ℝ → ℝ} {α γ k ρ s h b : ℝ}

/-- Use the actual conditional expectation separately at each pair of parameters. -/
noncomputable def sectionError (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (k : ℝ) (n : ℕ) (s x : ℝ) :=
  P[rawError X Y u v s (scale n) k x | F (s-400*scale n).toNNReal]

theorem scalarBound (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    {n : ℕ} (hs : 400*scale n < s) {L : ℝ → ℝ} (iL : Integrable (fun x => weight x * L x))
    {ε C K : ℝ} (he : 0 < ε)
    (localEst : ∀ᵐ x, (∫ w, max (sectionError P F X Y u v k n s x w) 0 ∂P) ≤
      ε*C*scale n^ρ + K*L x) :
    scalarIncrement (meanGap P (realPath X) (realPath Y)) k n s ≤
      ε * (C * (∫ x, weight x) + 1) * scale n ^ ρ + K * (∫ x, weight x * L x) := by
  let f := realPath X
  let g := realPath Y
  let G := meanGap P f g
  let E := sectionError P F X Y u v k n s
  have hn := scalePos n
  have sp : 0 < s := by linarith
  have ig := (gapAtTime px py mx my sp).1
  obtain ⟨it,ih,ij,ie,id⟩ := signedIdentity px py hn hs k ig
    (gapOnSlab px py mx my sp hn) E (ae_of_all _ fun _ => EventuallyEq.rfl)
  let U (x : ℝ) := ε*C*scale n^ρ*weight x + K*(weight x * L x)
  have ci := weight_integrable.const_mul (ε * C * scale n ^ ρ)
  have di := iL.const_mul K
  have iu : Integrable U := ci.add di
  have up : ∀ᵐ x, weight x * (∫ w, max (E x w) 0 ∂P) ≤ U x := by
    filter_upwards [localEst] with x hx
    exact (mul_le_mul_of_nonneg_left hx (show 0 ≤ weight x from (Real.exp_pos _).le)).trans_eq
      (by unfold U; ring)
  have un : 0 ≤ ∫ x, U x := integral_nonneg_of_ae (up.mono fun x hx =>
    (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => le_max_right _ _)).trans hx)
  refine le_trans (b := ∫ x, U x) (max_le ?_ un) ?_
  · rw [div_le_iff₀ (Real.rpow_pos_of_pos hn _),mul_comm]
    refine weightedComparison (G := G) hn it ih ij ?_ id iu ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hp := mul_nonneg hn.le hr.1
      unfold G meanGap
      rw [← integral_const_mul]
      exact integral_mono_of_nonneg (ae_of_all _ fun w => (heatGapBound hp _ _).1)
        (ig.const_mul _) (ae_of_all _ fun w => (heatGapBound hp _ _).2)
    filter_upwards [ie,up] with x hx hu
    exact (mul_le_mul_of_nonneg_left
      (integral_mono hx hx.pos_part (fun _ => le_max_left _ _)) (Real.exp_pos _).le).trans hu
  unfold U
  rw [integral_add ci di,integral_const_mul,integral_const_mul]
  linarith [mul_pos he (Real.rpow_pos_of_pos hn ρ)]

theorem scalarWindow (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (rx : restartInput P F Φ X k ρ) (ry : restartInput P F Φ Y k ρ)
    (wx : weightFamily P X k ρ) (wy : weightFamily P Y k ρ)
    (loc : localInput P F Φ X Y k ρ (sectionError P F X Y u v k))
    {a b : ℝ} (ha : 0 < a) (ab : a < b) :
    let R := scalarIncrement (meanGap P (realPath X) (realPath Y)) k
    (∀ᶠ n in atTop, IntegrableOn (R n) (Icc a b)) ∧
    Tendsto (fun n => (∫ s in Icc a b, R n s) / scale n ^ ρ) atTop (𝓝 0) := by
  obtain ⟨_,_,ix⟩ := wx a (b+2) 128 ha (by linarith) le_rfl
  obtain ⟨_,_,iy⟩ := wy a (b+2) 128 ha (by linarith) le_rfl
  obtain ⟨U,p,ux⟩ := wx (a/2) (b+2) (256*402) (by linarith) (by linarith) (by norm_num)
  obtain ⟨V,q,uy⟩ := wy (a/2) (b+2) (256*402) (by linarith) (by linarith) (by norm_num)
  obtain ⟨N,ib,pos,mono,id⟩ := areaSequence px py mΦ dom rx ry ha ix iy
  let L := stepLoss P F Φ X Y k ρ
  let D := fun n s => ∫ x, weight x * L n s x
  obtain ⟨M,hm,hp,tel⟩ := defectTransport (D := D) ab.le ib pos mono id
  have it := lossTransportIntegrable (ρ := ρ) (L := D) ab ib id
  have cp : 0 < (U+V) * (∫ x, weight x) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (add_pos p q).le
      (integral_nonneg fun _ => (Real.exp_pos _).le)) zero_lt_one
  refine localToGlobal (D := D) cp hm hp tel ?_
  intro ε he
  obtain ⟨K,e⟩ := loc ε he
  refine ⟨K,?_⟩
  filter_upwards [it,scalesSmall (half_pos ha)] with n i hn
  have sub : Icc a b ⊆ Ioi (400*scale n) :=
    fun _ hs => show 400*scale n < _ by linarith [hs.1,scalePos n]
  refine ⟨i,scalarMeasurable (gapLocally px py mx my) ha k n,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset sub (e n)] with s hs h
  obtain ⟨iL,r⟩ := lossLocalBound px py mΦ dom rx ry ix iy ux uy hs hn he
    (sectionError P F X Y u v k n s) h
  exact ⟨le_max_right _ _,scalarBound px py mx my (sub hs) iL he r⟩

/-- The open pair estimates only concern the actual processes, filtration and
driver-dependent fields. No auxiliary version of the conditional error is required. -/
noncomputable def pairEstimates (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω)
    (α γ ρ : ℝ) : Prop :=
  let k := SHEClosed.Joint.scaling α γ
  let E := sectionError P F X Y u v k
  (∃ b : ℝ, 0 < b ∧ linearInput P F X Y u v α γ b k) ∧
    offInput P X k E ∧ offInput P Y k E ∧ rigidityInput P F Φ X Y u v γ k ρ

theorem criticalBySections (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1 / α ≤ γ) (hg' : γ < 1) (_hr : 0 < ρ) (_hr' : ρ < 1/2)
    (_hμ : μ ≠ 0) (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (dim : 1 - 2 * ρ ≤ (3 - α) / (α * (1 - γ)) - 1)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (vx : variationInput P μ X) (vy : variationInput P μ Y)
    (rx : restartInput P F Φ X (SHEClosed.Joint.scaling α γ) ρ)
    (ry : restartInput P F Φ Y (SHEClosed.Joint.scaling α γ) ρ)
    (wx : weightFamily P X (SHEClosed.Joint.scaling α γ) ρ)
    (wy : weightFamily P Y (SHEClosed.Joint.scaling α γ) ρ)
    (pair : pairEstimates P F Φ X Y u v α γ ρ) :
    ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
  let k := SHEClosed.Joint.scaling α γ
  obtain ⟨⟨b,hb,lin⟩,offX,offY,rigid⟩ := pair
  have clk : clockInput P F u v α γ b k (sectionError P F X Y u v k) :=
    clockFromSections px.predictable py.predictable ha hg hg' hb
      (fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => EventuallyEq.rfl) lin
  have est := localFromClock px py ha hg hg' hb mΦ dom rx ry wx wy clk offX offY rigid
  let f := realPath X
  let g := realPath Y
  have loc := gapLocally px py mx my
  have initial := initialByVariation vx.1 vy.1 vx.2 vy.2
  have ht : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have pos (s) : 0 ≤ meanGap P f g s := integral_nonneg fun _ => gap_nonneg _ _
  have zero : ∀ᵐ s ∂volume.restrict (Ioi 0), meanGap P f g s = 0 := by
    refine positiveTimeCover fun a b a0 ab =>
      distributionZeroOn loc pos initial
        (criticalDistribution loc scalePos ht ((threshold ha ha' hg hg').mp dim) ?_) a0 ab
    intro a b ha hab
    rcases hab.eq_or_lt with rfl|lt
    · exact ⟨fun _ _ => 0, by simp, by simp⟩
    obtain ⟨i,small⟩ := scalarWindow px py mΦ dom mx my rx ry wx wy est ha lt
    refine ⟨scalarIncrement (meanGap P f g) k,small,?_⟩
    filter_upwards [i] with n hi
    exact ⟨hi,ae_of_all _ fun s => ⟨le_max_right _ _, scalarUpper _ _ _ _⟩⟩
  have eq : ∀ᵐ s ∂volume.restrict (Ioi 0), ∀ᵐ w ∂P, f w s = g w s := by
    filter_upwards [zero,ae_restrict_mem measurableSet_Ioi] with s hz hs
    have dz := (integral_eq_zero_iff_of_nonneg (fun _ => gap_nonneg _ _)
      (gapAtTime px py mx my hs).1).mp hz
    exact dz.mono fun _ h => gap_separates h
  have right := ((rightOfPath px).and (rightOfPath py)).mono
    (fun _ h t ht => And.intro (h.1 t ht) (h.2 t ht))
  filter_upwards [denseAgreement right eq] with w hw
  intro t
  simpa [f,g,realPath] using hw t t.2

universe w

/-- Original Gaussian pathwise-uniqueness predicate, conditional on the
remaining one-solution and same-white-noise estimates. -/
theorem gaussianBySections (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (hμ : μ ≠ 0)
    (dim : 1 - 2 * ρ ≤ (3 - 2) / (2 * (1 - γ)) - 1)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (marginal : ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (W : WhiteNoise Q G)
      {A : Paths.Process S} {a : Paths.Field S}, Gaussian.Solution W γ μ A a →
        massInput Q μ A ∧ variationInput Q μ A ∧
        restartInput Q G Φ A (SHEClosed.Joint.scaling 2 γ) ρ ∧
        weightFamily Q A (SHEClosed.Joint.scaling 2 γ) ρ)
    (compare : ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (W : WhiteNoise Q G)
      {A B : Paths.Process S} {a b : Paths.Field S},
      Gaussian.Solution W γ μ A a → Gaussian.Solution W γ μ B b →
        pairEstimates Q G Φ A B a b 2 γ ρ) :
    Gaussian.PathwiseUnique.{w} γ μ := by
  intro S mS Q iQ G r c W A B a b ha hb
  obtain ⟨mx,vx,rx,wx⟩ := marginal W ha
  obtain ⟨my,vy,ry,wy⟩ := marginal W hb
  have pair := compare W ha hb
  exact criticalBySections (by norm_num : (1:ℝ) < 2) le_rfl hg hg' hr hr' hμ ha.paths hb.paths
    dim mΦ dom mx my vx vy rx ry wx wy pair

/-- Original stable pathwise-uniqueness predicate, with the same marked PRM
in the comparison. The theorem also supplies the equivalent nonlocal formulation. -/
theorem stableBySections (a : Stable.Index) (hg : 1 / a.val ≤ γ) (hg' : γ < 1)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (hμ : μ ≠ 0)
    (dim : 1 - 2 * ρ ≤ (3 - a.val) / (a.val * (1 - γ)) - 1)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (marginal : ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (D : Stable.MarkedPRM a Q G)
      {A : Paths.Process S} {u : Paths.Field S}, Stable.LocalSolution D γ μ A u →
        massInput Q μ A ∧ variationInput Q μ A ∧
        restartInput Q G Φ A (SHEClosed.Joint.scaling a.val γ) ρ ∧
        weightFamily Q A (SHEClosed.Joint.scaling a.val γ) ρ)
    (compare : ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (D : Stable.MarkedPRM a Q G)
      {A B : Paths.Process S} {u v : Paths.Field S},
      Stable.LocalSolution D γ μ A u → Stable.LocalSolution D γ μ B v →
        pairEstimates Q G Φ A B u v a.val γ ρ) :
    Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false := by
  suffices z : Stable.SameNoise.{w} a γ μ true from ⟨z,(Stable.sameNoise_iff a γ μ).mp z⟩
  intro S mS Q iQ G r c D A B u v ha hb
  simp only [ite_true] at ha hb
  obtain ⟨mx,vx,rx,wx⟩ := marginal D ha
  obtain ⟨my,vy,ry,wy⟩ := marginal D hb
  have pair := compare D ha hb
  exact criticalBySections a.property.1 a.property.2.le hg hg' hr hr' hμ ha.paths hb.paths
    dim mΦ dom mx my vx vy rx ry wx wy pair

end CriticalGeometry
