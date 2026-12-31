import SHEUnified.R3.NonexplosiveDual
import SHEUnified.CompletedPath

/-! Use the actual all-time killed chain on the completed space, including a
mark at the deterministic horizon. The tagged path uses the same marks. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified.Theory14 Unified.Theory14.Dual Unified.Theory14.Source.Lift
open SHEUnified SHEUnified.R3
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Laplace30.DualOrder.Lattice

variable {D : Finset ℤ} {L : Model D} {T : ℝ≥0} {Ω : Type}
    {N : ℤ → Ω → Measure Raw} {ω : Ω} {X U : ChainField Ω} {f : ℤ → ℝ}

theorem all_arrivals (ok : legal L T (positive (window T N)) ω) :
    arrivals L (positive (window T N)) (fun _ => ⊤) U ω =
      {p ∈ acceptedMarks L N U ω | p.2.1 ≤ T} := by
  rw [arrivals_positive, ← window_arrivals ok U]
  ext a
  by_cases hm : 1 ≤ window T N a.1 ω {a.2}
  · have ht : (a.2.1 : WithTop ℝ≥0) ≤ ↑T := WithTop.coe_le_coe.mpr (window_atom.mp hm).2
    simp only [arrivals, mem_ofPred_eq, ht, le_top, and_true]
  · simp [arrivals,hm]

theorem global_terminal_path (ok : legal L T (positive (window T N)) ω)
    (hd : GlobalDynamics L N f X U ω)
    (px : ∀ r i, 0 ≤ X (r,ω) i) (pu : ∀ r i, 0 ≤ U (r,ω) i) :
    ∃ p : Unified.Theory14.Path (scheme L) (pack D f) (T : ℝ) time (flow L)
        (points D (positive (window T N)) ω), pack D (X (T,ω)) = p.state T := by
  let M := positive (window T N)
  let τ : Ω → WithTop ℝ≥0 := fun _ => ⊤
  have safe : (T : WithTop ℝ≥0) < τ ω := WithTop.coe_lt_top _
  have ar : arrivals L M τ U ω = {p ∈ acceptedMarks L N U ω | p.2.1 ≤ T} :=
    all_arrivals ok
  have pos : ∀ r : ℝ≥0, (r : WithTop ℝ≥0) < τ ω → ∀ i ∈ D, 0 ≤ X (r,ω) i :=
    fun r _ i _ => px r i
  have pre : ∀ r ∈ Ioc 0 T, ∀ i ∈ D, 0 ≤ U (r,ω) i := fun r _ i _ => pu r i
  have left : ∀ r : ℝ≥0, 0 < r → (r : WithTop ℝ≥0) ≤ τ ω → ∀ i ∈ D,
      Tendsto (fun t => X (t,ω) i) (𝓝[<] r) (𝓝 (U (r,ω) i)) :=
    fun r hr _ => hd.left r hr
  have co : Coordinates L T M τ X U ω := by
    refine ⟨fun r _ => hd.right r,?_,?_⟩
    · intro r hr quiet
      apply hd.drift r hr.1
      intro a ha he
      rw [ar] at quiet
      exact quiet a ⟨ha,NNReal.coe_le_coe.mp (he.trans_le hr.2.le)⟩ he
    · intro a ha
      rw [ar] at ha
      exact hd.jump a ha.1
  have img := arrivals_image (N := M) safe ok pre
  have fin : (arrivals L M τ U ω).Finite := by rw [ar]; exact hd.finite T
  have dyn : Dynamics L T (points D M ω) (pack D f) (sample D X ω) (sample D U ω) := by
    refine ⟨?_,?_,?_,?_⟩
    · simp only [sample,Real.toNNReal_zero]
      funext j
      obtain ⟨i,hi⟩ := (D.orderIsoOfFin rfl).symm.surjective j
      rw [← hi]
      change (X (0,ω) (coord (site i))).toNNReal = (f (coord (site i))).toNNReal
      rw [coord_site,hd.init i i.property]
    · intro s p _ hs hst ht quiet
      apply co.pre_gap safe pos left hs hst ht
      rw [← img]
      rintro _ ⟨b,hb,rfl⟩
      exact quiet b hb
    · intro p hp i
      have har := (arrival_iff safe ok pre p).mpr hp
      have ht := (ok p hp.1).1
      have pxp : ∀ k ∈ D, 0 ≤ X (p.2.1,ω) k := fun k _ => px p.2.1 k
      simp only [sample,time,Real.toNNReal_coe,pack_site pxp,pack_site (pre _ ht)]
      simpa only [untag,Subtype.val_inj] using co.jump (untag p) har i i.property
    · intro s t hs hst ht quiet
      rcases hst.eq_or_lt with rfl | hst
      · exact trivial_gap _ _ _
      have hg := co.pre_gap safe pos left hs hst ht (by
        rw [← img]
        rintro _ ⟨b,hb,rfl⟩ h1 h2
        exact quiet b hb h1 h2.le)
      have h0 := hs.trans_lt hst
      have he := Real.coe_toNNReal t h0.le
      have eq : X (t.toNNReal,ω) = U (t.toNNReal,ω) := by
        by_contra hne
        obtain ⟨a,ha,ha'⟩ := (hd.changes _ (Real.toNNReal_pos.mpr h0)).mp hne
        have har : a ∈ arrivals L M τ U ω := by
          rw [ar]
          exact ⟨ha,ha'.trans_le (NNReal.coe_le_coe.mp (he.trans_le ht))⟩
        rw [← img] at har
        obtain ⟨b,hb,rfl⟩ := har
        have et : time b = t := (congrArg NNReal.toReal ha').trans he
        exact quiet b hb (hst.trans_eq et.symm) et.le
      change Unified.Theory14.Dual.gap L s t _ (pack D (X (t.toNNReal,ω)))
      rw [eq]
      exact hg
  refine ⟨dyn.interlaces.path (taken_of_localization safe fin pre),?_⟩
  change pack D (X (T,ω)) = sample D X ω (T:ℝ)
  simp [sample]

/-- No standard-Borel assumption on the completed sample space. -/
theorem completed_family_product (L : Model D) (hT : 0 < T) (f : Start D)
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Outcome D (endless L)))}
    {V W : Start D → ChainField (Outcome D (endless L))}
    (H : StrongFamily L (prob D (endless L)) F (driver (projection D (endless L))) V W)
    {x y : ℤ → ℝ} (hx : ∀ i ∈ D, 0 ≤ x i) (hy : ∀ i ∈ D, 0 ≤ y i) :
    (∫ ω, laplace L x (V f (T,ω)) ∂prob D (endless L)) *
      (∫ ω, laplace L y (V f (T,ω)) ∂prob D (endless L)) ≤
      ∫ ω, laplace L (x+y) (V f (T,ω)) ∂prob D (endless L) := by
  let : StandardBorelSpace (Source.Space D) := Source.space_standard D
  let B := fun ω => V f (T,ω)
  have mb : Measurable B := (H.adapted f T).mono (F.le T) le_rfl
  have pb : ∀ ω i, 0 ≤ B ω i := fun ω i => (H.nonnegative f (T,ω) i).1
  have mw : Measurable (fun ω => pack D (B ω)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_real_toNNReal.comp ((measurable_pi_apply (coord i)).comp mb)
  have I := ((raw_common_driver L).axis T).toSite.input
  have ok := ((window_axis (L := L) (projection_preserving D (endless L)) T).toSite).legal_ae
  apply laplace_product L mb pb hx hy
  have he (z : ℤ → ℝ) (hz : ∀ i ∈ D, 0 ≤ z i) :
      (fun ω => laplace L z (B ω)) = fun ω => test L.l (pack D z) (pack D (B ω)) := by
    funext ω
    exact (test_pack L hz (fun i _ => pb ω i)).symm
  change 0 ≤ covariance (fun ω => laplace L x (B ω)) (fun ω => laplace L y (B ω))
    (prob D (endless L))
  rw [he x hx,he y hy]
  refine completed_path_covariance I (scheme L) (pack D f.val) (NNReal.coe_pos.mpr hT)
    time (flow L) mw (simple I) ?_ L.hl _ _
  filter_upwards [H.paths,ok] with ω ho legal
  exact global_terminal_path legal (ho.1 f)
    (fun r i => (H.nonnegative f (r,ω) i).1) (fun r i => (H.nonnegative f (r,ω) i).2)

end Unified.Laplace30.DualOrder.Lattice
