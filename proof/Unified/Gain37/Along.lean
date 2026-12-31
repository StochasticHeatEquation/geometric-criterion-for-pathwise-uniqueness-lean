import Unified.Gain37.Joint

/-! Specialization to a single failed family and the order of choices of the
old-center lemma. Countably many independent finite lists are interleaved.
No small rate is deduced by dividing a general o(1) by a vanishing mass. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Gain37
open ManyLog ManySamples Local16 Local17.Physical
open DotTakeover.LocalizedAncestor (domain)
open DotTakeover.LocalizedAncestor.Many (OldCenterInput)
open G23.Sampling (Profile)
open VisitPair (FirstWindow)
universe u v
variable {α γ H D ρ : ℝ} {p : ℕ → ManyLog.Pair.{0} α γ}
set_option maxHeartbeats 1200000

theorem options (d : Data α γ) :
    ∃ H D : ℝ, 32 ≤ H ∧ 2*(2*H+4) ≤ D ∧
      ∀ q : ℕ, ∃ W : Windows, W.H = H ∧ W.D = D ∧ W.lap = lead d.admissible ∧
      W.C₂ = Cutoff D (powerIndex α γ) q ∧
      FirstWindow.{0} α γ W.H W.C₂ W.first W.C₀ ∧ Nonempty (Errors.{0} α γ W) := by
  obtain ⟨H,hH,win⟩ := ((eventually_ge_atTop (32:ℝ)).and
    (ManySamples.two_visits_actual_L53.{0} d.admissible)).exists
  let D := 2*(2*H+4)
  have hD : 0 < D := by unfold D; linarith
  refine ⟨H,D,hH,le_rfl,?_⟩
  intro q
  let C₂ := Cutoff D (powerIndex α γ) q
  have hC₂ : 0 < C₂ := cutoff_pos hD q
  obtain ⟨c,C,hc,hC,one,R,B,U,hR,hB,hU,second⟩ := win C₂ hC₂
  let W : Windows :=
    { H := H, D := D, C₂ := C₂, C₀ := C, first := c, C₁ := U, R := R, second := B,
      lap := lead d.admissible, H_large := hH, D_large := le_rfl, C₂_pos := hC₂,
      C₀_pos := hC, first_pos := hc, C₁_pos := hU, R_large := hR, second_pos := hB,
      lap_pos := lead_pos d.admissible }
  exact ⟨W,rfl,rfl,rfl,rfl,one,⟨VisitPair.ToMany.errors (W:=W) one second
    (short_profiles (W:=W) (lead_short d.admissible))⟩⟩

theorem along (d : Data α γ) (W : Windows) (e : Errors.{0} α γ W)
    (one : FirstWindow.{0} α γ W.H W.C₂ W.first W.C₀)
    (tail : MaxSmall p) (hm : ∀ N, Small p (e.many d N)) {a : ℝ}
    (anc : ∀ᶠ N : ℕ in atTop, Below (fun _ => a*N)
      (fun n => ∑ i ∈ band N, ancestor W.H W.D W.C₂ (p n) i)) :
    ∀ᶠ N : ℕ in atTop, Below (fun _ => W.second*W.first*a*N)
      (fun n => ∑ i ∈ band N, W.values d p i n) := by
  filter_upwards [anc,band_large ((W.J_large d).eventually (eventually_ge_atTop 1))]
    with N hA hJ
  have hV := visits (hm N)
  simp only [ManySamples.ancestor_eq W] at hA
  exact sum_grids (N:=N) (J:=W.J d) (η:=W.η d) (W:=W.weight α γ)
    (A:=fun i n => W.ancestor (p n) i) (E:=fun i n => W.firstMass (p n) i)
    (S:=fun i l n => W.sample d (p n) i l)
    (fun i hi => ⟨hJ i hi,W.eta_positive d i,W.weight_pos α γ i⟩)
    W.first_pos W.second_pos hA (fun _ hi => first_grid one tail hV hi)
    (fun _ hi _ hl => second_grid tail hV hi hl)

/-- Extra finite lists can be stipulated before selecting the counterexamples.
B106 and L52 fix the positive lower mass at each n, select a sufficiently small
regularization for all the lists and control the actual maximal-mass tail. -/
theorem joint_failure (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ)
    (anchor : Windows)
    (win : FirstWindow.{0} α γ anchor.H anchor.C₂ anchor.first anchor.C₀)
    (extra : ℕ → List Profile.{1}) (fail : ¬ LogGain.{u} α γ d.C d.G) :
    ∃ p : ℕ → Pair.{0} α γ, Sampling d p cap ∧ MaxSmall p ∧
      (∀ N, Terminals (lead d.admissible) N p) ∧ (∀ j, Small p (extra j)) ∧
      RawRate d anchor p ∧ ∀ᵐ z ∂domain 1, ¬ AtCenter p z.1 z.2 := by
  obtain ⟨H,D,hH,hD,choose⟩ := options d
  choose W wH wD wL wC one err using choose
  let e := fun q => Classical.choice (err q)
  let lists := fun j : ℕ => extra j ++ (e j.unpair.1).both d j.unpair.2
  obtain ⟨p,hp,tail,paid,raw⟩ := joint_sequence d anchor win lists fail
  have all (q i : ℕ) : Small p ((e q).both d i) := by
    have h := paid (Nat.pair q i)
    simp only [lists,Nat.unpair_pair] at h
    exact h.restrict (fun _ hx => List.mem_append.mpr (.inr hx))
  have lower (q N : ℕ) : Small p ((e q).many d N) :=
    (all q N).restrict (fun _ hx => List.mem_append.mpr (.inl hx))
  have upper (q i : ℕ) : Small p ((e q).upper d i) :=
    (all q i).restrict (fun _ hx => List.mem_append.mpr (.inr hx))
  refine ⟨p,hp,tail,?_,fun j => (paid j).restrict (fun _ hx => List.mem_append.mpr (.inl hx)),raw,?_⟩
  · intro N
    rw [← wL 0]
    exact terminals (lower 0 N)
  by_contra seen
  obtain ⟨q,a,ha,anc⟩ := selected_ancestors (p:=p) seen hH hD
  have lo := along d (W q) (e q) (one q) tail (lower q) (a:=a)
    (by rw [wH q,wD q,wC q]; exact anc)
  have up := sample_upper d (W q) (e q) (radius_of_return d.admissible r) p cap hp
    (Eventually.of_forall (upper q))
  exact incompatible (x:=(W q).values d p)
    (mul_pos (mul_pos (W q).second_pos (W q).first_pos) ha) lo up

/-- A fixed first window can be chosen before invoking joint_failure.
Its raw short rates are available in addition to all paired profiles. -/
theorem selected_failure (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ)
    (extra : ℕ → List Profile.{1}) (fail : ¬ LogGain.{u} α γ d.C d.G) :
    ∃ p : ℕ → Pair.{0} α γ, Sampling d p cap ∧ MaxSmall p ∧
      (∀ N, Terminals (lead d.admissible) N p) ∧ (∀ j, Small p (extra j)) ∧
      ∀ᵐ z ∂domain 1, ¬ AtCenter p z.1 z.2 := by
  obtain ⟨_,_,_,_,tab⟩ := options d
  obtain ⟨W,_,_,_,_,win,_⟩ := tab 0
  obtain ⟨p,hp,tail,term,paid,_,h⟩ := joint_failure d r W win extra fail
  exact ⟨p,hp,tail,term,paid,h⟩

/-- Optional lists let the ancestor proof require further ordinary rate
estimates. Even these are fixed before choosing the physical sequence. -/
def SelectedCenters (d : Data α γ) : Prop :=
  ∃ extra : ℕ → List Profile.{1}, ∀ p : ℕ → Pair.{0} α γ, Sampling d p cap →
    MaxSmall p → (∀ N, Terminals (lead d.admissible) N p) →
    (∀ j, Small p (extra j)) → Seen p

def Pointwise (d : Data α γ) : Prop :=
  ∀ p : ℕ → Pair.{0} α γ, Sampling d p cap → MaxSmall p →
    (∀ N, Terminals (lead d.admissible) N p) →
    ∀ t ∈ Icc (5/4:ℝ) (3/2), ∀ y : ℝ, |y| ≤ 1 → AtCenter p t y

theorem pointwise_of_uniform (d : Data α γ)
    (h : OldCenterInput.{0} d (lead d.admissible)) : Pointwise d := by
  obtain ⟨L,B,c,hL,hB,hc,go⟩ := h
  intro p hp _ terminal t ht y hy
  exact ⟨L,B,c,hL,hB,hc,go.mono (fun N hN => hN p cap hp (terminal N) t ht y hy)⟩

theorem selected_of_pointwise (d : Data α γ) (old : Pointwise d) : SelectedCenters d :=
  ⟨fun _ => [],fun p hp tail t _ => seen_of_all (old p hp tail t)⟩

theorem selected_log (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ)
    (old : SelectedCenters d) : LogGain.{u} α γ d.C d.G := by
  obtain ⟨extra,h⟩ := old
  by_contra fail
  obtain ⟨p,hp,tail,terminal,small,zero⟩ := selected_failure d r extra fail
  exact h p hp tail terminal small zero

theorem pointwise_log (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ)
    (old : Pointwise d) : LogGain.{u} α γ d.C d.G :=
  selected_log d r (selected_of_pointwise d old)

end Unified.Gain37
