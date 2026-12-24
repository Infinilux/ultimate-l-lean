import RouteAOccupiedCells
import UltimateL_WoodinSteelOrdinalCut
import UltimateL_WoodinGHReadyWadgeTable
import UltimateL_WoodinGHLocalOmegaReplay
import UltimateL_WoodinHCPackedAnchor

namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
def FirstOmitted (U P rank ζ : M.Domain) : Prop :=
  (∀ γ,M.mem γ ζ → ∃ B,M.mem B U ∧ M.mem B P ∧ Rd_entry_d B γ rank) ∧
    ¬ ∃ B,M.mem B U ∧ M.mem B P ∧ Rd_entry_d B ζ rank

include Z in
private theorem row_in_limit {R S U β V c B : M.Domain}
    (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (rU : M.mem R U) (vU : M.mem V U) (cU : M.mem c U)
    (br : M.MemberSubset B R) (row : ∀ x,M.mem x R → (Rd_entry_d c x V ↔ M.mem x B)) :
    M.mem B U := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 2 := ⟨fun i => [c,V].get i,fun _=>c⟩
  obtain ⟨D,dU,dr⟩ := plain_jensen_limit_separation Z lim tr lev rU φ ρ
    (Fin.cases cU (Fin.cases vU (fun i=>i.elim0)))
  have eq : D=B := Z.1.eq_of_same_members D B (fun x=>by
    rw [dr];simp only [schema_read,φ,rd_entry0_sat_l Z.1]
    change (M.mem x R ∧ Rd_entry_d c x V) ↔ M.mem x B
    exact ⟨fun h=>(row x h.1).mp h.2,fun h=>⟨br x h,(row x (br x h)).mpr h⟩⟩)
  exact eq ▸ dU

set_option maxHeartbeats 1600000 in
theorem common_table {w R S A β U P α rank ζ D : M.Domain}
    (real : Baire_d J w R) (seed : UltimateL.Intro.Seed (M:=M) A R S)
    (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U) (sU : M.mem S U) (ready : GhReadyAt S U sU)
    (rw : RankedWadge (D:=M) w R P α rank) (cut : FirstOmitted U P rank ζ)
    (zlim : M.IsLimitOrdinal ζ) (cf : ¬ M.IsCofinality J w ζ)
    (df : M.IsSetFunctionFromTo J D w U) (sub : ∀ i B,Rd_entry_d i B D → M.MemberSubset B R) :
    ∃ V,M.mem V U ∧ ∀ i B,Rd_entry_d i B D →
       ∃ c,M.mem c R ∧ ∀ x,M.mem x R → (Rd_entry_d c x V ↔ M.mem x B) := by
  have tr := seed.transitive
  have ut := ja_transitive_l S (ZF.models_kpi_l Z) tr lev.2
  have rS : M.mem R S := by
    obtain ⟨p,pa,tc⟩ := seed;exact tc.1 p tc.2.1 R ((pa R).mpr (.inr rfl))
  have rU := ut S sU R rS
  obtain ⟨pow,oa,fn,onto,cmp⟩ := rw
  have initial B (bU:M.mem B U) (bP:M.mem B P) γ (bγ:Rd_entry_d B γ rank) : M.mem γ ζ := by
    have γα := (fn.bound_l bγ).2
    rcases KP.ordinal_trichotomy_l K (oa.mem γα) zlim.1 with eq|low|high
    · exact (cut.2 ⟨B,bU,bP,eq ▸ bγ⟩).elim
    · exact low
    · have zα := oa.transitive γ γα ζ high
      obtain ⟨C,cP,cζ⟩ := onto ζ zα
      have cr := (pow C).mp cP
      obtain ⟨V,T,vU,_,table⟩ := gh_ready_real_table Z real seed ut sU ready bU
      obtain ⟨t,tR,row⟩ := table.1 C cr (.inl ((cmp C cP B bP ζ zα γ γα cζ bγ).mpr high))
      exact (cut.2 ⟨C,row_in_limit Z lim tr lev rU vU (ut R rU t tR) cr row,cP,cζ⟩).elim
  obtainₛ (point) F,ff,fr := ⟪i ∈ w ↦ γ ∈ ζ | ∃ B ∈ U,rd_entry0_sat_l(i,B,D) ∧ rd_entry0_sat_l(B,γ,rank)⟫ using J
  case value =>
    intro i iw
    obtain ⟨B,bU,iB⟩ := df.2.2 i iw
    have bp := (pow B).mpr (sub i B iB)
    obtain ⟨γ,_,bγ⟩ := fn.2.1 B bp
    refine ⟨γ,initial B bU bp γ bγ,⟨B,bU,iB,bγ⟩,?_⟩
    rintro γ' ⟨B',_,iB',bγ'⟩
    obtain rfl := df.1.2 i B B' iB iB'
    exact (fn0_function_l K fn).1.2 B γ γ' bγ bγ'
  obtain ⟨b,bζ,bound⟩ := gh_local_omega_ordinal_bound Z real.1 zlim cf ff
  obtain ⟨C,cU,cP,cb⟩ := cut.1 b bζ
  obtain ⟨V,T,vU,_,tab⟩ := gh_ready_real_table Z real seed ut sU ready cU
  refine ⟨V,vU,fun i B iB=>?_⟩
  obtain ⟨γ,_,iγ⟩ := ff.2.2 i (df.input_mem_of_pairMember iB)
  obtain ⟨_,B',_,iB',bγ⟩ := (fr i γ).mp iγ
  obtain rfl := df.1.2 i B B' iB iB'
  have br := sub i B iB
  exact tab.1 B br (.inl ((cmp B ((pow B).mpr br) C cP γ (fn.bound_l bγ).2 b (fn.bound_l cb).2 bγ cb).mpr (bound i γ iγ)))

private set_predicate PackedUnion / packedUnion_m (w R f g c V x) in M :=
  ⟪∃ i ∈ w,∃ a ∈ R,GhPackedRow(w,f,g,c,i,a) ∧ rd_entry0_sat_l(a,x,V)⟫
private theorem packedUnion_delta {n} (w R f g c V x : Term n) :
    (packedUnion_m w R f g c V x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (ghPackedRow_delta ..) (rd_entry0_delta_l ..)))

set_option maxHeartbeats 1500000 in
theorem packed_union_in_level {w R f g S β U V D : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w)
    (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (rU : M.mem R U) (wU : M.mem w U) (vU : M.mem V U)
    (df : M.IsSetFunctionFromTo J D w U)
    (rows : ∀ i B,Rd_entry_d i B D → ∃ c,M.mem c R ∧ ∀ x,M.mem x R → (Rd_entry_d c x V ↔ M.mem x B)) :
    ∃ E,M.mem E U ∧ ∀ x,M.mem x E ↔ M.mem x R ∧ ∃ i B,M.mem i w ∧ Rd_entry_d i B D ∧ M.mem x B := by
  obtainₛ X,xx := ⟪w ∪ R⟫
  obtainₛ T,trel,read := ⟪i,c ∈ X | ∃ B ∈ U, rd_entry0_sat_l(i,B,D) ∧
    ∀ x ∈ R, rd_entry0_sat_l(c,x,V) ↔ x ∈ B⟫ using J
  obtain ⟨F,ff,sel⟩ := dc_uniformize_l Z real.1 dc (X:=R) (R:=T) (by
    intro i iw
    obtain ⟨B,bU,iB⟩ := df.2.2 i iw
    obtain ⟨c,cr,cv⟩ := rows i B iB
    exact ⟨c,cr,(read i c).mpr ⟨(xx i).mpr (.inl iw),(xx c).mpr (.inr cr),B,bU,iB,cv⟩⟩)
  obtain ⟨c,cr,pr⟩ := gh_encode_packed_chart Z real idx (fn0_function_l K ff)
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ packedUnion_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ packedUnion_delta .. }
  let ρ : Env M 6 := ⟨fun i=>[w,R,f,g,c,V].get i,fun _=>w⟩
  let ut := ja_transitive_l S (ZF.models_kpi_l Z) tr lev.2
  obtain ⟨E,eU,er⟩ := plain_jensen_limit_separation Z lim tr lev rU φ ρ
    (Fin.cases wU (Fin.cases rU (Fin.cases (ut R rU f ((real.2 f).mpr (fn0_function_l K idx.fst)))
     (Fin.cases (ut R rU g ((real.2 g).mpr (fn0_function_l K idx.snd))) (Fin.cases (ut R rU c cr)
     (Fin.cases vU (fun i=>i.elim0)))))))
  refine ⟨E,eU,fun x=>?_⟩
  rw [er];simp only [schema_read,φ,packedUnion_sat_l Z.1]
  change (M.mem x R ∧ PackedUnion w R f g c V x) ↔ _
  apply and_congr_right;intro xr
  constructor
  · rintro ⟨i,iw,a,_,row,ax⟩
    have ia := (pr i a).mpr ⟨iw,row⟩
    obtain ⟨_,_,B,_,iB,law⟩ := (read i a).mp (sel i a ia)
    exact ⟨i,B,iw,iB,(law x xr).mp ax⟩
  · rintro ⟨i,B,iw,iB,xb⟩
    obtain ⟨a,ar,ia⟩ := (fn0_function_l K ff).2.2 i iw
    obtain ⟨_,_,B',_,iB',law⟩ := (read i a).mp (sel i a ia)
    obtain rfl := df.1.2 i B B' iB iB'
    exact ⟨i,iw,a,ar,((pr i a).mp ia).2,(law x xr).mpr xb⟩

#print axioms common_table
#print axioms packed_union_in_level
end UltimateL.RouteA
