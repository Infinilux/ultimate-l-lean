import UltimateL_WoodinGHHfStage
import UltimateL_WoodinGHNormSuccessorSeparation

/-! A real chart for *the full ambient* P(V_omega), not a supposed
smallness principle. A single actual Jensen successor above a genuine
limit over all reals contains both the full ambient power object and
the graph of the decoding surjection. Bits are read against truly
internally finite membership diagrams, also in nonstandard models. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1400000

private set_predicate HfPowerEdge / hfPowerEdge_m (w T E B o V R Y p) in M :=
  ⟪∃ r ∈ R, ∃ z ∈ Y, kpair0_sat_l(p,r,z) ∧ ∀ x ∈ V, x ∈ z ↔ GhHfMark(w,T,E,B,o,r,x)⟫

private theorem edge_delta {n} (w T E B o V R Y p : Term n) :
    (hfPowerEdge_m w T E B o V R Y p).IsDelta0 := .existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (.forallMem _ (.iff (.mem ..) (gh_hf_mark_delta ..)))))

theorem gh_norm_hf_marked_code {w R T E B o d V y : M.Domain} (real : Baire_d J w R)
    (space : Fseq_space_d J w w T) (num : Gs_index_d w T E)
    (ow : M.mem o w) (dw : M.mem d w) (ne : o ≠ d) (rb : Rd_closed_d B) (ob : M.mem o B)
    (hf : V_d J w V) (sub : M.MemberSubset y V) :
    ∃ r, M.mem r R ∧ ∀ x, M.mem x V → (M.mem x y ↔ GhHfMark w T E B o r x) := by
  obtainₛ A,mark := ⟪k ∈ w | ∃ x ∈ y, GhHfLabel(w,T,E,B,o,x,k)⟫
  obtain ⟨r,fn,bits⟩ := gh_hf_bits Z ow dw ne w A
  refine ⟨r,(real.2 _).mpr fn,fun x xv=>⟨?_,?_⟩⟩
  · intro xy
    obtain ⟨k,kw,label⟩ := gh_hf_cover Z real.1 space num ow dw ne hf rb ob (sub x xy)
    exact ⟨k,kw,(bits k kw).mp ((mark k).mpr ⟨kw,x,xy,label⟩),label⟩
  · rintro ⟨k,kw,bit,label⟩
    obtain ⟨_,a,ay,lab⟩ := (mark k).mp ((bits k kw).mpr bit)
    exact gh_hf_unique Z real.1 num lab label ▸ ay

theorem gh_norm_hf_power_chart {w R S b C D V : M.Domain} (real : Baire_d J w R)
    (tr : M.TransitiveSet S) (lim : M.IsLimitOrdinal b) (low : Ja_d S b C) (wb : M.mem w b)
    (rc : M.mem R C) (step : Jh_step_d C D) (hf : V_d J w V) :
    ∃ Y G, M.mem Y D ∧ M.IsPowerSetOf Y V ∧ M.mem G D ∧ M.IsSetFunctionFromTo J G R Y ∧
      M.IsSetSurjectiveOnto J G R Y := by
  have hw := real.1
  have tC := ja_transitive_l S K₁ tr low.2
  obtain ⟨rud,sub,cd⟩ := jh_step_spec_l K₁ step
  have wc := ja_ordinal_subset_l K₁ tr lim.1 low.2 w wb
  obtain ⟨B,jb⟩ := ja_value_exists_l S K₁ w
  have bc := ja_mem_l S K₁ wb jb low.2
  have tB := ja_transitive_l S K₁ tr jb
  have rb := plain_jensen_limit_rud Z (hw.isLimitOrdinal K) ⟨hw.isOrdinal K,jb⟩
  have wB := ja_ordinal_subset_l K₁ tr (hw.isOrdinal K) jb
  obtain ⟨T,tc,sp⟩ := gh_club_words Z hw lim tr low wc bc rb wB
  obtain ⟨E,ec,num⟩ := gh_club_word_index Z hw lim tr low wc bc tB rb wB tc sp
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨d,sd,dw⟩ := hw.1.2 o ow
  have ne : o ≠ d := fun e=>KP.mem_irrefl_d K o (e ▸ sd.predecessor_mem)
  have inC y (yv : M.MemberSubset y V) := gh_hf_powers Z real lim tr low wb rc hf yv
  have vc := inC V (fun _=>id)
  let σ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.subset .newest (.bound 1)
    delta0 := deltaₛ .atom _ _ _ }
  let env : Env M 1 := ⟨fun _=>V,fun _=>V⟩
  obtain ⟨Y,yd,cutY⟩ := gh_norm_successor_separation Z tC step cd σ env (fun _=>sub V vc)
  have power : M.IsPowerSetOf Y V := by
    intro y
    change M.mem y Y ↔ M.MemberSubset y V
    rw [cutY];simp only [σ,schema_eval,Formula.satisfies_subset_iff]
    exact ⟨And.right,fun yv=>⟨inC y yv,yv⟩⟩
  obtain ⟨L,ld,prod⟩ := gh_club_product Z rud (sub R rc) yd
  let φ : Delta0UnarySchema 8 := {
    code := closedₛ hfPowerEdge_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
    delta0 := deltaₛ edge_delta .. }
  let ρ : Env M 8 := ⟨fun j=>[w,T,E,B,o,V,R,Y].get j,fun _=>V⟩
  obtain ⟨G,gd,cut⟩ := gh_norm_successor_separation Z tC step ld φ ρ
    (Fin.cases (sub _ wc) (Fin.cases (sub _ tc) (Fin.cases (sub _ ec) (Fin.cases (sub _ bc)
     (Fin.cases (sub _ (tC w wc o ow)) (Fin.cases (sub _ vc) (Fin.cases (sub _ rc)
     (Fin.cases yd (fun j=>j.elim0)))))))))
  let read := fun r y=>∀ x, M.mem x V → (M.mem x y ↔ GhHfMark w T E B o r x)
  have mat p : M.mem p G ↔ M.mem p L ∧ HfPowerEdge w T E B o V R Y p := by
    rw [cut];simp only [φ,schema_eval,hfPowerEdge_sat_l Z.1];rfl
  have edge r y : Rd_entry_d r y G ↔ M.mem r R ∧ M.mem y Y ∧ read r y := by
    constructor
    · rintro ⟨p,pc,pg⟩
      obtain ⟨_,r',rr,y',yy,pc',v⟩ := (mat p).mp pg
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pc pc'
      exact ⟨rr,yy,v⟩
    · rintro ⟨rr,yy,v⟩
      obtain ⟨p,pc⟩ := J.total r y
      exact ⟨p,pc,(mat p).mpr ⟨(prod p).mpr ⟨r,rr,y,yy,pc⟩,r,rr,y,yy,pc,v⟩⟩
  have fn : Fn0_d R Y G := by
    refine ⟨fun p pg=>(prod p).mp ((mat p).mp pg).1,?_,?_⟩
    · intro r rr
      obtainₛ y,vals := ⟪x ∈ V | GhHfMark(w,T,E,B,o,r,x)⟫
      have yY := (power y).mpr (fun x xy=>((vals x).mp xy).1)
      exact ⟨y,yY,(edge r y).mpr ⟨rr,yY,fun x xv=>(vals x).trans (and_iff_right xv)⟩⟩
    · intro r _ y yy a ay ry ra
      apply Z.1.eq_of_same_members
      intro x
      constructor
      · intro xy
        have xv := (power y).mp yy x xy
        exact (((edge r a).mp ra).2.2 x xv).mpr ((((edge r y).mp ry).2.2 x xv).mp xy)
      · intro xa
        have xv := (power a).mp ay x xa
        exact (((edge r y).mp ry).2.2 x xv).mpr ((((edge r a).mp ra).2.2 x xv).mp xa)
  refine ⟨Y,G,yd,power,gd,fn0_function_l K fn,?_⟩
  intro y yy
  obtain ⟨r,rr,rd⟩ := gh_norm_hf_marked_code Z real sp num ow dw ne rb (wB o ow) hf ((power y).mp yy)
  exact ⟨r,rr,(edge r y).mpr ⟨rr,yy,rd⟩⟩

#print axioms gh_norm_hf_marked_code
#print axioms gh_norm_hf_power_chart
end UltimateL.Intro.RankMarker
