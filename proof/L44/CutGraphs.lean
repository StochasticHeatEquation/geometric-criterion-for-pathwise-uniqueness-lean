import L44.History

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.DotTakeover.L44

open Unified.Theory10
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian eval_no_atom)

set_option maxHeartbeats 1200000

variable {G G' : Set (ℝ≥0 × ℝ)} {C : Set ℝ≥0}

theorem Plan.leftInterval {r : List Stage} {T : ℝ≥0}
    (hp : Plan G r T) :
    ∀ c ∈ Ioc 0 T, ∃ b < c, ∃ I : ℝ × ℝ,
      ∀ t ∈ Ioc b c, ∀ y : ℝ, (t,y) ∈ G ↔ y ∈ (openInterval I).V := by
  induction hp with
  | start =>
    intro c hc
    exact (not_lt_of_ge hc.2 hc.1).elim
  | @next r z _ _ hfit ih =>
    intro c hc
    rcases lt_or_ge z.cut c with hl|hr
    · refine ⟨z.cut,hl,z.domain,?_⟩
      intro t ht
      exact hfit.inside t ⟨ht.1,ht.2.trans hc.2⟩
    exact ih c ⟨hc.1,hr⟩

theorem wiener_cut_clear (x : ℝ) {c : ℝ≥0} (hc : 0 < c)
    (I : ℝ × ℝ) :
    ∀ᵐ w ∂Wiener, x + w c ≠ I.1 ∧ x + w c ≠ I.2 := by
  filter_upwards [eval_no_atom Wiener_brownian hc (I.1-x),
    eval_no_atom Wiener_brownian hc (I.2-x)] with w h₁ h₂
  change w c ≠ I.1 - x at h₁
  change w c ≠ I.2 - x at h₂
  constructor
  · intro he
    exact h₁ (by linarith)
  · intro he
    exact h₂ (by linarith)

theorem cut_path_inside (hC : C.Finite)
    {f : ℝ≥0 → ℝ} (hf : Continuous f)
    {b c : ℝ≥0} (hbc : b < c) {I : ℝ × ℝ}
    (hin : ∀ t ∈ Ioo b c, t ∉ C → f t ∈ (openInterval I).V)
    (h₁ : f c ≠ I.1) (h₂ : f c ≠ I.2) :
    f c ∈ (openInterval I).V := by
  let B : Set ℝ≥0 := {t | t ∈ C ∧ t ≠ c}
  have hB : B.Finite := hC.subset fun _ ht => ht.1
  have hclosed : IsClosed ((f ⁻¹' Icc I.1 I.2) ∪ B) :=
    (isClosed_Icc.preimage hf).union hB.isClosed
  obtain ⟨d,hbd,hdc⟩ := exists_between hbc
  have hsub : Ico d c ⊆ (f ⁻¹' Icc I.1 I.2) ∪ B := by
    intro t ht
    by_cases hcut : t ∈ C
    · exact Or.inr ⟨hcut,ht.2.ne⟩
    have he := hin t ⟨hbd.trans_le ht.1,ht.2⟩ hcut
    change I.1 < f t ∧ f t < I.2 at he
    exact Or.inl ⟨he.1.le,he.2.le⟩
  have hcl := closure_minimal hsub hclosed
  rw [closure_Ico hdc.ne] at hcl
  rcases hcl (right_mem_Icc.mpr hdc.le) with he|he
  · change I.1 ≤ f c ∧ f c ≤ I.2 at he
    exact ⟨lt_of_le_of_ne he.1 h₁.symm,lt_of_le_of_ne he.2 h₂⟩
  · change c ∈ C ∧ c ≠ c at he
    exact (he.2 rfl).elim

/-- For each starting point one Wiener-full set works simultaneously
for every horizon, including all deterministic cut times. -/
theorem cutGraphs_ae (hC : C.Finite) (hsub : G ⊆ G')
    (hoff : ∀ t ∉ C, ∀ y : ℝ, (t,y) ∈ G' → (t,y) ∈ G)
    (hleft : ∀ c ∈ C, ∃ b < c, ∃ I : ℝ × ℝ,
      ∀ t ∈ Ioc b c, ∀ y : ℝ, (t,y) ∈ G ↔ y ∈ (openInterval I).V)
    (x : ℝ) :
    ∀ᵐ w ∂Wiener, ∀ s : ℝ≥0,
      (∀ q ≤ s, (q,x + w q) ∈ G) ↔
      (∀ q ≤ s, (q,x + w q) ∈ G') := by
  have hcuts : ∀ᵐ w ∂Wiener, ∀ c ∈ C,
      (∀ t ≤ c, (t,x + w t) ∈ G') → (c,x + w c) ∈ G := by
    apply (ae_ball_iff hC.countable).mpr
    intro c hc
    obtain ⟨b,hbc,I,hI⟩ := hleft c hc
    have hpos : 0 < c := (show (0 : ℝ≥0) ≤ b from bot_le).trans_lt hbc
    filter_upwards [wiener_cut_clear x hpos I] with w hw h
    apply (hI c ⟨hbc,le_rfl⟩ _).mpr
    refine cut_path_inside (f := fun t => x + w t) (I := I)
      hC (continuous_const.add w.continuous) hbc ?_ hw.1 hw.2
    intro t ht hnc
    exact (hI t ⟨ht.1,ht.2.le⟩ _).mp (hoff t hnc _ (h t ht.2.le))
  filter_upwards [hcuts] with w hw s
  constructor
  · intro h t ht
    exact hsub (h t ht)
  · intro h t ht
    by_cases hc : t ∈ C
    · exact hw t hc (fun q hq => h q (hq.trans ht))
    exact hoff t hc _ (h t ht)

theorem cutGraphs_event_ae (hC : C.Finite) (hsub : G ⊆ G')
    (hoff : ∀ t ∉ C, ∀ y : ℝ, (t,y) ∈ G' → (t,y) ∈ G)
    (hleft : ∀ c ∈ C, ∃ b < c, ∃ I : ℝ × ℝ,
      ∀ t ∈ Ioc b c, ∀ y : ℝ, (t,y) ∈ G ↔ y ∈ (openInterval I).V)
    (x : ℝ) (s : ℝ≥0) :
    {w : Traj | ∀ q ≤ s, (q,x + w q) ∈ G} =ᵐ[Wiener]
      {w : Traj | ∀ q ≤ s, (q,x + w q) ∈ G'} := by
  filter_upwards [cutGraphs_ae hC hsub hoff hleft x] with w hw
  change (∀ q ≤ s, (q,x + w q) ∈ G) ↔
    (∀ q ≤ s, (q,x + w q) ∈ G')
  exact hw s

theorem cutGraphs_real (hC : C.Finite) (hsub : G ⊆ G')
    (hoff : ∀ t ∉ C, ∀ y : ℝ, (t,y) ∈ G' → (t,y) ∈ G)
    (hleft : ∀ c ∈ C, ∃ b < c, ∃ I : ℝ × ℝ,
      ∀ t ∈ Ioc b c, ∀ y : ℝ, (t,y) ∈ G ↔ y ∈ (openInterval I).V)
    (x : ℝ) (s : ℝ≥0) :
    Wiener.real {w : Traj | ∀ q ≤ s, (q,x + w q) ∈ G} =
      Wiener.real {w : Traj | ∀ q ≤ s, (q,x + w q) ∈ G'} :=
  congrArg ENNReal.toReal (measure_congr (cutGraphs_event_ae hC hsub hoff hleft x s))

theorem Plan.cutGraphsReal {r : List Stage} {T : ℝ≥0}
    (hp : Plan G r T) (hC : C.Finite) (hcuts : C ⊆ Ioc 0 T)
    (hsub : G ⊆ G')
    (hoff : ∀ t ∉ C, ∀ y : ℝ, (t,y) ∈ G' → (t,y) ∈ G)
    (x : ℝ) (s : ℝ≥0) :
    Wiener.real {w : Traj | ∀ q ≤ s, (q,x + w q) ∈ G} =
      Wiener.real {w : Traj | ∀ q ≤ s, (q,x + w q) ∈ G'} :=
  cutGraphs_real hC hsub hoff (fun c hc => hp.leftInterval c (hcuts hc)) x s

#print axioms Plan.leftInterval
#print axioms wiener_cut_clear
#print axioms cut_path_inside
#print axioms cutGraphs_ae
#print axioms cutGraphs_event_ae
#print axioms cutGraphs_real
#print axioms Plan.cutGraphsReal

end Unified.DotTakeover.L44
