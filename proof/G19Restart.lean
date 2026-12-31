import G19StagePull

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Physical27 Unified.LinearInputs16
open scoped NNReal ENNReal Topology InnerProductSpace Unified.Conv
noncomputable section
namespace SHEUnified.Group19.Killed.Full
open DotIntegrals.Future

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T l r s : ℝ≥0} {C Cm : Set Ω} {Θ : Ω → Ω}
    {μm μp : Start Ω} {bm bp um up : Field Ω} {Ym Yp Mm Mp : Process Ω}
    {α : ℝ} {A : Segment} {μ : Start Ω} {b u : Field Ω}
    {Xm Xp X : ℝ≥0 → Start Ω}

variable {V : Family Ω Conv.Space} {S : Family Ω ℝ}


structure Controls (P : Measure Ω) (F : Filtration ℝ≥0 m) (t T : ℝ≥0)
    (C : Set Ω) (Θ : Ω → Ω) (α : ℝ) (V : Family Ω Conv.Space) (S : Family Ω ℝ) : Prop where
  dv : ∀ l r, t ≤ l → r ≤ T → Determined P l r (V l r)
  ds : ∀ l r, t ≤ l → r ≤ T → Determined P l r (S l r)
  rv : ∀ l r, t ≤ l → r ≤ T → RestrictedRule P F C Θ l r α (operatorAt P l r (V l r))
  rs : ∀ l r, t ≤ l → r ≤ T → RestrictedRule P F C Θ l r α (operatorAt P l r (S l r))
  iv : ∀ l r, t ≤ l → r ≤ T → RestrictedRule P F C id l r α (operatorAt P l r (V l r))
  ir : ∀ l r, t ≤ l → r ≤ T → RestrictedRule P F C id l r α (operatorAt P l r (S l r))
  uniq : ∀ (A : Segment) (l r : ℝ≥0) (seed : Ω → Plane → ℝ) (b u v : Field Ω),
    BoundedMultiplier F l r α b → good P F l r u → good P F l r v →
      Equation A.flow (V l r) P l r seed b u → Equation A.flow (V l r) P l r seed b v →
        ∀ᵐ w ∂P, read u w =ᵐ[strip l r] read v w

variable {νm νp : Start Ω} {L : List (ℝ≥0 × Segment)}

/-- The two starts for this stage may be the post-noise states obtained
from the preceding stage. Equality of the entire random measures is proved
at every deterministic time in the closed stage. -/
theorem one_stage (ha : α ≤ 2)
    (d : Inputs P F C Cm Θ t T α μm μp bm bp Ym Yp Mm Mp)
    (k : Controls P F t T C Θ α V S) (hl : t ≤ l) (hr : r ≤ T)
    (he : ∀ᵐ w ∂P.restrict C, νm (Θ w) = νp w)
    (hm : Stage A P F l r V S νm bm um Xm)
    (hp : Stage A P F l r V S νp bp up Xp) (s : ℝ≥0) (hs : s ∈ Icc l r) :
    ∀ᵐ w ∂P.restrict C, Xm s (Θ w) = Xp s w := by
  have R := restrict_time d.R hl hr
  have R' := restrict_id (T:=r) P R.event
  have em := restrict_same (sameMultiplier_prod d.mult) hl hr
  have ep : sameMultiplier P C id l r bp bp :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => rfl
  have hi : ∀ᵐ w ∂P.restrict C, νp (id w) = νp w := ae_of_all _ fun _ => rfl
  have bm' := restrict_bound d.bmo hl hr
  have bp' := restrict_bound d.bpo hl hr
  have u := star_good (transport R) R.event (fun j hj => R.past j hj.1 hj.2) hm.energy
  have v := star_good (transport R') R.event (causal_id R.event) hp.energy
  have fields := k.uniq A l r _ bp _ _ bp' u v
    (stage_pull ha R he bm' em (k.dv _ _ hl hr) (k.rv _ _ hl hr) hm)
    (stage_pull ha R' hi bp' ep (k.dv _ _ hl hr) (k.iv _ _ hl hr) hp)
  have hsr := hs.2.trans hr
  have one (q : ℚ) : ∀ᵐ w ∂P.restrict C, cdf (Xm s (Θ w)) q = cdf (Xp s w) q := by
    have m' := test_pull ha (restrict_time R le_rfl hs.2) he (restrict_bound bm' le_rfl hs.2)
      (restrict_same em le_rfl hs.2) (k.ds _ _ hl hsr) (k.rs _ _ hl hsr) hm hs q
    have p' := test_pull ha (restrict_time R' le_rfl hs.2) hi (restrict_bound bp' le_rfl hs.2)
      (restrict_same ep le_rfl hs.2) (k.ds _ _ hl hsr) (k.ir _ _ hl hsr) hp hs q
    have e : equalOn P l s (drive (observe A s q) bp (star l r C Θ um))
        (drive (observe A s q) bp (star l r C id up)) := by
      filter_upwards [fields] with w hw
      filter_upwards [hw.filter_mono (ae_mono (subdomain le_rfl hs.2))] with p hq
      simp only [drive,hq]
    filter_upwards [m',p',ae_restrict_of_ae (operator_respects P l s (S l s) _ _ e)]
      with w hw hw' eq
    exact hw.trans ((congrArg (_ + ·) eq).trans hw'.symm)
  filter_upwards [ae_all_iff.mpr one] with w hw
  exact cdf_eq hw

theorem through_changes (ha : α ≤ 2)
    (d : Inputs P F C Cm Θ t T α μm μp bm bp Ym Yp Mm Mp)
    (k : Controls P F t T C Θ α V S) (hl : t ≤ l)
    (he : ∀ᵐ w ∂P.restrict C, νm (Θ w) = νp w)
    (hm : Evolves P F V S T bm Xm l A L νm)
    (hp : Evolves P F V S T bp Xp l A L νp) :
    ∀ s ∈ Icc l T, ∀ᵐ w ∂P.restrict C, Xm s (Θ w) = Xp s w := by
  induction L generalizing l A νm νp with
  | nil =>
    rw [Evolves] at hm hp
    obtain ⟨um,m'⟩ := hm.2
    obtain ⟨up,p'⟩ := hp.2
    exact one_stage ha d k hl le_rfl he m' p'
  | cons x L ih =>
    obtain ⟨r,B⟩ := x
    rw [Evolves] at hm hp
    obtain ⟨hlr,hr,_,⟨um,m'⟩,rm⟩ := hm
    obtain ⟨_,_,_,⟨up,p'⟩,rp⟩ := hp
    have prev := one_stage ha d k hl hr he m' p'
    intro s hs
    rcases le_total s r with h|h
    · exact prev s ⟨hs.1,h⟩
    · exact ih (hl.trans hlr) (prev r ⟨hlr,le_rfl⟩) rm rp s ⟨h,hs.2⟩

theorem restart_success (ha : α ≤ 2)
    (d : Inputs P F C Cm Θ t T α μm μp bm bp Ym Yp Mm Mp)
    (k : Controls P F t T C Θ α V S)
    (hm : Evolves P F V S T bm Xm t A L μm)
    (hp : Evolves P F V S T bp Xp t A L μp)
    (ym : MassVersion P t T Xm Ym) (yp : MassVersion P t T Xp Yp) :
    ∀ᵐ w ∂P.restrict C, ∀ f g : ℝ≥0 → ℝ,
      flag Cm Ym Mm t T f g (Θ w) = flag C Yp Mp t T f g w := by
  have h := through_changes ha d k le_rfl d.start hm hp
  have tr := transport d.R
  refine success_pullback_fixed tr (F.le t _ d.R.event) d.maps d.ht d.ym d.yp d.mm d.mp ?_ d.em
  intro s hs
  filter_upwards [h s hs,tr.pull (ym s hs),ae_restrict_of_ae (yp s hs)] with w e a b'
  rw [a,b',e]

end SHEUnified.Group19.Killed.Full
end
