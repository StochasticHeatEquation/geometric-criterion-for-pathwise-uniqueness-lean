import CMMarkUniform

/-! Half-period rotation of the uniform mark. The endpoint 1 is
fixed, so this is an involution even at the closed upper boundary. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable (a : Index) {c u v z : ℝ}

def turn (u : ℝ) : ℝ :=
  if u < 1/2 then 1/2 + u else if u < 1 then -(1/2) + u else u

theorem turn_meas : Measurable turn :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.add measurable_id)
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_const.add measurable_id) measurable_id)

theorem turn_in (hu : u ∈ Icc 0 1) : turn u ∈ Icc 0 1 := by
  obtain ⟨h1,h2⟩ := hu
  unfold turn
  split_ifs <;> constructor <;> linarith

theorem turn_twice (hu : u ∈ Icc 0 1) : turn (turn u) = u := by
  obtain ⟨h1,h2⟩ := hu
  unfold turn
  split_ifs <;> linarith

theorem turn_band {s t h : ℝ} (he : ∀ x ∈ Ico s t, turn x = h+x) :
    (volume.restrict (Ico s t)).map turn =
      volume.restrict (Ico (h+s) (h+t)) := by
  have hm := measurePreserving_add_left (volume : Measure ℝ) h
  have e : (fun x => h+x) ⁻¹' Ico (h+s) (h+t) = Ico s t := by ext; simp
  have ha : turn =ᵐ[volume.restrict (Ico s t)] (fun x => h+x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact he x hx
  rw [Measure.map_congr ha,← e,← Measure.restrict_map hm.measurable measurableSet_Ico,hm.map_eq]

theorem turn_uniform : MeasurePreserving turn (volume.restrict (Icc 0 1))
    (volume.restrict (Icc 0 1)) := by
  have h1 := turn_band (s:=0) (t:=1/2) (h:=1/2)
    (fun x hx => by rw [turn,ite_eq_left hx.2])
  have h2 := turn_band (s:=1/2) (t:=1) (h:=-(1/2))
    (fun x hx => by rw [turn,ite_eq_right (not_lt.mpr hx.1),ite_eq_left hx.2])
  norm_num at h1 h2
  have e : Ico (0:ℝ) 1 = Ico 0 (1/2) ∪ Ico (1/2) 1 := by
    ext x
    simp only [mem_union,mem_Ico]
    constructor
    · intro h
      rcases lt_or_ge x (1/2) with h'|h'
      · exact Or.inl ⟨h.1,h'⟩
      · exact Or.inr ⟨h',h.2⟩
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> constructor <;> linarith
  have hd : Disjoint (Ico (0:ℝ) (1/2)) (Ico (1/2) 1) :=
    Set.disjoint_left.mpr fun _ h h' => h.2.not_ge h'.1
  refine ⟨turn_meas,?_⟩
  rw [← restrict_Ico_eq_restrict_Icc,e,Measure.restrict_union hd measurableSet_Ico,
    Measure.map_add _ _ turn_meas,h1,h2,add_comm]

def exchange (c z : ℝ) := unrank a c (turn (rank a c z))

theorem exchange_in (hc : 1 < c) (hz : z ∈ Icc 1 c) : exchange a c z ∈ Icc 1 c :=
  unrank_in a hc (turn_in (rank_in a hc hz))

theorem exchange_twice (hc : 1 < c) (hz : z ∈ Icc 1 c) :
    exchange a c (exchange a c z) = z := by
  have h := rank_in a hc hz
  rw [exchange,exchange,rank_after a hc (turn_in h).2,turn_twice h,
    unrank_after a hc (zero_lt_one.trans_le hz.1)]

theorem exchange_up (hc : 1 < c) (hz : z ∈ Icc 1 c) (hl : rank a c z < 1/2) :
    z < exchange a c z ∧ exchange a c z = unrank a c (rank a c z + 1/2) := by
  have h := rank_in a hc hz
  have ht := exchange_in a hc hz
  refine ⟨((rank_inc a hc).lt_iff_lt
    (show z ∈ Ioi 0 from zero_lt_one.trans_le hz.1)
    (show exchange a c z ∈ Ioi 0 from zero_lt_one.trans_le ht.1)).mp ?_,?_⟩
  · rw [exchange,rank_after a hc (turn_in h).2,turn,ite_eq_left hl]
    linarith
  · rw [exchange,turn,ite_eq_left hl,add_comm]

theorem exchange_law (hc : 1 < c) :
    MeasurePreserving (exchange a c) ((marks a).restrict (Icc 1 c))
      ((marks a).restrict (Icc 1 c)) := by
  have ht : MeasurePreserving turn (flat a c) (flat a c) :=
    ⟨turn_meas,by rw [flat,Measure.map_smul,turn_uniform.map_eq];exact turn_meas.aemeasurable⟩
  exact (uniform_unrank a hc).comp (ht.comp (rank_uniform a hc))

end DotCM.Gate
#check @DotCM.Gate.turn_meas
#print axioms DotCM.Gate.turn_meas
#check @DotCM.Gate.turn_in
#print axioms DotCM.Gate.turn_in
#check @DotCM.Gate.turn_twice
#print axioms DotCM.Gate.turn_twice
#check @DotCM.Gate.turn_band
#print axioms DotCM.Gate.turn_band
#check @DotCM.Gate.turn_uniform
#print axioms DotCM.Gate.turn_uniform
#check @DotCM.Gate.exchange_in
#print axioms DotCM.Gate.exchange_in
#check @DotCM.Gate.exchange_twice
#print axioms DotCM.Gate.exchange_twice
#check @DotCM.Gate.exchange_up
#print axioms DotCM.Gate.exchange_up
#check @DotCM.Gate.exchange_law
#print axioms DotCM.Gate.exchange_law
