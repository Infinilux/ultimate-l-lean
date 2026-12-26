import RouteALocalEdges
import RouteARealMenu
import UltimateL_WoodinGHLocalMarkedChart
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_predicate SeqRow / seqRow_m (w R f g e Q i j c) in M :=
  ⟪∃ F G, rd_entry0_sat_l(i,F,Q) ∧ rd_entry0_sat_l(j,G,Q) ∧ RoutedBlock(w,R,f,g,e,i,j,F,G,c)⟫
set_predicate ValAt / valAt_m (w R f g e Q a y) in M :=
  ⟪∃ i ∈ w, ∃ p ∈ R, GhOmegaRoute(w,R,f,g,e,i,a,p) ∧ ∃ F, rd_entry0_sat_l(i,F,Q) ∧ rd_entry0_sat_l(p,y,F)⟫

set_option maxHeartbeats 1200000 in
theorem block_sequence {w R f g e Q S β U : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (rU : M.mem R U) (wb : M.mem w β) (wU : M.mem w U)
    (cross : ∀ B,M.mem B U → ∀ a,M.mem a β → ∃ Y,M.mem Y U ∧ Relative.Ja_value_d B a Y)
    (ew : M.mem e w) (qf : M.IsSetFunctionFromTo J Q w U) :
    ∃ D,M.IsSetFunctionFromTo J D w U ∧ (∀ k B,Rd_entry_d k B D → M.MemberSubset B R) ∧
     ∀ c,(∃ k B,M.mem k w ∧ Rd_entry_d k B D ∧ M.mem c B) ↔
       M.mem c R ∧ ∃ i,M.mem i w ∧ ∃ j,M.mem j w ∧ SeqRow w R f g e Q i j c := by
  have repr i j (iw : M.mem i w) (jw : M.mem j w) :
      ∃ B,M.mem B U ∧ ∀ c,M.mem c B ↔ M.mem c R ∧ SeqRow w R f g e Q i j c := by
    obtain ⟨F,fU,iF⟩ := qf.2.2 i iw
    obtain ⟨G,gU,jG⟩ := qf.2.2 j jw
    obtain ⟨B,bU,law⟩ := actual_local_block Z real idx lim tr lev rU wb wU cross ew iw jw fU gU
    refine ⟨B,bU,fun c=>(law c).trans (and_congr_right (fun _=>⟨fun x=>⟨F,G,iF,jG,x⟩,?_⟩))⟩
    rintro ⟨F',G',iF',jG',x⟩
    exact qf.1.2 i F' F iF' iF ▸ qf.1.2 j G' G jG' jG ▸ x
  obtainₛ (point) D,df,read := ⟪k ∈ w ↦ B ∈ U | ∃ i ∈ w, ∃ j ∈ w,
    rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ∧
    ∀ c,c ∈ B ↔ (c ∈ R ∧ SeqRow(w,R,f,g,e,Q,i,j,c))⟫ using J
  case value =>
    intro k kw
    obtain ⟨i,iw,ki⟩ := idx.fst.2.1 k kw
    obtain ⟨j,jw,kj⟩ := idx.snd.2.1 k kw
    obtain ⟨B,bU,law⟩ := repr i j iw jw
    refine ⟨B,bU,⟨i,iw,j,jw,ki,kj,law⟩,?_⟩
    rintro B' ⟨i',_,j',_,ki',kj',law'⟩
    obtain rfl := (fn0_function_l K idx.fst).1.2 k i i' ki ki'
    obtain rfl := (fn0_function_l K idx.snd).1.2 k j j' kj kj'
    exact Z.1.eq_of_same_members B B' fun c=>(law c).trans (law' c).symm
  refine ⟨D,df,?_,?_⟩
  · intro k B kB c cb
    obtain ⟨_,_,_,_,_,_,_,law⟩ := (read k B).mp kB
    exact ((law c).mp cb).1
  · intro c
    constructor
    · rintro ⟨k,B,_,kB,cb⟩
      obtain ⟨_,i,iw,j,jw,_,_,law⟩ := (read k B).mp kB
      obtain ⟨cr,x⟩ := (law c).mp cb
      exact ⟨cr,i,iw,j,jw,x⟩
    · rintro ⟨cr,i,iw,j,jw,x⟩
      let o := real.1.isOrdinal K
      obtain ⟨k,p⟩ := oc_pair_exists_l J Z (o.mem iw) (o.mem jw)
      have kw := oc_pair_natural_l J Z real.1 iw jw p
      obtain ⟨B,_,kB⟩ := df.2.2 k kw
      obtain ⟨_,i',_,j',_,ki',kj',law⟩ := (read k B).mp kB
      obtain ⟨ki,kj⟩ := (idx.read k i j).mpr ⟨iw,jw,p⟩
      obtain rfl := (fn0_function_l K idx.fst).1.2 k i i' ki ki'
      obtain rfl := (fn0_function_l K idx.snd).1.2 k j j' kj kj'
      exact ⟨k,B,kw,kB,(law c).mpr ⟨cr,x⟩⟩

set_option maxHeartbeats 1500000 in
theorem joined_names {w R f g e Q U F₀ H : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ew : M.mem e w)
    (qf : M.IsSetFunctionFromTo J Q w U) (zero : Rd_entry_d e F₀ Q)
    (mark : GhLiteralAnchors (M:=M) w R f g F₀)
    (typed : ∀ i F,Rd_entry_d i F Q → M.IsSetFunctionFromTo J F R U)
    (hread : ∀y,M.mem y H ↔ ∃i,M.mem i w ∧ AtG R Q i y) :
    ∃ N,M.IsSetFunctionFromTo J N R H ∧ M.IsSetSurjectiveOnto J N R H ∧
      GhLiteralAnchors (M:=M) w R f g N ∧
      ∀a b c u v,GhCodePair w f g a b c → Rd_entry_d a u N → Rd_entry_d b v N →
       ((∃ i,M.mem i w ∧ ∃j,M.mem j w ∧ SeqRow w R f g e Q i j c) ↔ M.mem u v) := by
  obtainₛ (point) N,nf,nr := ⟪a ∈ R ↦ y ∈ H | ValAt(w,R,f,g,e,Q,a,y)⟫ using J
  case value =>
    intro a ar
    obtain ⟨i,iw,p,pr,ap⟩ := gh_omega_route_total (f:=f) (g:=g) ew ar
    obtain ⟨F,_,iF⟩ := qf.2.2 i iw
    obtain ⟨y,_,py⟩ := (typed i F iF).2.2 p pr
    refine ⟨y,(hread y).mpr ⟨i,iw,F,iF,p,pr,py⟩,⟨i,iw,p,pr,ap,F,iF,py⟩,?_⟩
    rintro y' ⟨j,_,q,qr,aq,G,jG,qy⟩
    obtain ⟨rfl,rfl⟩ := gh_omega_route_unique Z real idx pr qr ap aq
    obtain rfl := qf.1.2 i F G iF jG
    exact (typed i F iF).1.2 p y y' py qy
  refine ⟨N,nf,?_,?_,?_⟩
  · intro y yh
    obtain ⟨i,iw,F,iF,p,pr,py⟩ := (hread y).mp yh
    obtain ⟨a,ar,ap⟩ := gh_omega_route_onto (e:=e) Z real idx iw pr
    exact ⟨a,ar,(nr a y).mpr ⟨ar,i,iw,p,pr,ap,F,iF,py⟩⟩
  · intro y a yr pair
    have ar := (real.2 a).mpr (fn0_function_l K pair.1)
    exact (nr a y).mpr ⟨ar,e,ew,a,ar,gh_omega_route_literal Z real idx yr pair,F₀,zero,mark y a yr pair⟩
  · intro a b c u v cc au bv
    obtain ⟨ar,i,iw,p,pr,ap,F,iF,pu⟩ := (nr a u).mp au
    obtain ⟨br,j,jw,q,qr,bq,G,jG,qv⟩ := (nr b v).mp bv
    constructor
    · rintro ⟨i',_,j',_,F',G',iF',jG',a',ar',b',br',cc',p',pr',q',qr',ap',bq',u',v',pu',qv',uv⟩
      have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf b br) (rf a' ar') (rf b' br') cc cc'
      obtain ⟨rfl,rfl⟩ := gh_omega_route_unique Z real idx pr pr' ap ap'
      obtain ⟨rfl,rfl⟩ := gh_omega_route_unique Z real idx qr qr' bq bq'
      obtain rfl := qf.1.2 i F F' iF iF'
      obtain rfl := qf.1.2 j G G' jG jG'
      obtain rfl := (typed i F iF).1.2 p u u' pu pu'
      obtain rfl := (typed j G jG).1.2 q v v' qv qv'
      exact uv
    · intro uv
      exact ⟨i,iw,j,jw,F,G,iF,jG,a,ar,b,br,cc,p,pr,q,qr,ap,bq,u,v,pu,qv,uv⟩
#print axioms block_sequence
#print axioms joined_names
end UltimateL.RouteA
